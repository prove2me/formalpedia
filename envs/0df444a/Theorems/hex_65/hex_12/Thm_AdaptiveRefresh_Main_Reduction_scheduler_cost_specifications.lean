-- Prove2me | Theorems.hex_65.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_cost_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_cost_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T22:01:43.842315+00:00
-- url     : https://prove2.me/theorems/6512d7c8-1db5-52c7-8221-6879650655a4
-- title:
--   Amortized work accounting for child lifetimes and scheduler frames
-- statement:
--   The scheduler bounds the work of child creation, deletion repair, and administrative steps by the corresponding update records. Replacing a child's work account preserves the prefix bounds, including after retirement.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_29.hex_28.Def_AdaptiveRefresh_Main_Reduction_SchedulerCosts

set_option autoImplicit false

open private graphIDs from Definitions.hex_29.hex_28.Def_AdaptiveRefresh_Main_Reduction_SchedulerCosts

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_cost_specifications :
  (∀ (a : ChildWorkAccount) {initRate deletionRate : ℕ}
    (hInit : a.startupWork ≤ initRate * a.creationRecords)
    (hIdle : a.deletions = 0 → a.deletionWork = 0)
    (hDelete : a.deletionWork ≤ deletionRate * (a.deletions + 1)),
    a.work ≤ max initRate (2 * deletionRate) * a.records) ∧
  (∀ (accounts : List ChildWorkAccount)
    {initRate deletionRate budget : ℕ}
    (hRecords : (accounts.map ChildWorkAccount.records).sum ≤ budget)
    (hChild : ∀ a ∈ accounts,
      a.startupWork ≤ initRate * a.creationRecords ∧
      (a.deletions = 0 → a.deletionWork = 0) ∧
      a.deletionWork ≤ deletionRate * (a.deletions + 1)),
    (accounts.map ChildWorkAccount.work).sum ≤ max initRate (2 * deletionRate) * budget) ∧
  (∀ {bits regs virtual stores gap ticks : ℕ}
    (writes : stores ≤ virtual)
    (bound : ticks ≤ (virtual*(4*bits+18)+2)+(regs*(4*bits+11)+24)+
      (12*bits+46+gap*(3+(28*bits+197))+stores*(23+2*(1+(bits+4)*(11+4*(bits+4)))+(28*bits+197)))),
    ticks ≤ 768*(regs+1)*(bits+1)^2*(virtual+gap+1)) ∧
  (∀ {bits regs parents edges virtual ticks : ℕ}
    (bound : ticks ≤ 4*bits+48+(((regs+1)*(4*bits+11)+4)+((12*bits+45)+(7*parents+26*edges+43)))+
      768*(regs+1)*(bits+1)^2*(virtual+edges+1)),
    ticks ≤ 1024*(regs+1)*(bits+1)^2*(virtual+(2+parents+edges))) ∧
  (∀ {physical virtual records machineRate childRate : ℕ}
    (ram : physical ≤ machineRate*(virtual+records)) (sampler : virtual ≤ childRate*records),
    physical ≤ (machineRate*(childRate+1))*records) ∧
  (∀ {bits rows edits retired scanWork total : ℕ}
    (editCount : edits ≤ rows) (retiredCount : retired ≤ rows+1)
    (scan : scanWork ≤ (28*bits+158)*edits+(8*bits+75)*retired+(8*bits+25))
    (gates : total ≤ scanWork+9),
    total ≤ (36*bits+267)*(rows+1)) ∧
  (∀ {bits regs branches native ticks : ℕ} (add : Bool)
    (bound : ticks ≤ (2*branches+3)+(3+((if add then 41 else 24)+
        (24+regs*(4*bits+11)+((if add then 7 else 3)+1))))+
        (native*(4*bits+18)+2+(regs*(4*bits+11)+24+(2*(4*bits+6)+8)+3))),
    ticks ≤ 128*(regs+branches+1)*(bits+1)*(native+1)) ∧
  (∀ {bits rows rawEdits rebased startupRate normalize replay restore total : ℕ}
    (rawSize : rawEdits ≤ rows) (normalizedSize : rebased ≤ rows)
    (normalizeCost : normalize ≤ 4*bits+24+7*(3*rows+1)+((8*bits+54)*rawEdits+2)+7+
      ((8*bits+60)*rows+2)+7)
    (replayCost : replay ≤ (28*bits+158)*rebased+(8*bits+25)+startupRate*rebased)
    (restoreCost : restore ≤ 6+(12*bits+46+7*(3*rows+1)))
    (charged : total ≤ normalize+replay+restore+1),
    total ≤ (startupRate+64*bits+400)*(rows+1)) ∧
  (∀ (height credit : ℕ → ℕ) (steps : ℕ)
    (growth : ∀ i < steps, height (i+1) ≤ height i+credit i),
    ((List.range steps).map fun i => max (height i) (height (i+1))-min (height i) (height (i+1))).sum+
      height steps ≤ height 0+2*((List.range steps).map credit).sum) ∧
  (∀ {callbackRate virtualRate : ℕ}
    (account : ChildDeletionCharge callbackRate)
    (samplerBudget : account.virtual ≤ virtualRate*(account.deletions+1)),
    account.physical ≤ (callbackRate*(3*virtualRate+1))*(account.deletions+1)) ∧
  (∀ {callbackRate virtualRate loadRate : ℕ}
    (account : ChildDeletionCharge callbackRate) (creationRecords startupWork : ℕ)
    (startup : startupWork ≤ loadRate*creationRecords)
    (samplerBudget : account.virtual ≤ virtualRate*(account.deletions+1)),
    let a := account.toWorkAccount creationRecords startupWork
    a.startupWork ≤ loadRate*a.creationRecords ∧ (a.deletions = 0 → a.deletionWork = 0) ∧
      a.deletionWork ≤ (callbackRate*(3*virtualRate+1))*(a.deletions+1)) ∧
  (∀ (accounts : List ChildWorkAccount)
    {loadRate eraseRate adminRate rootRate rows frames rootWork administrative total : ℕ}
    (hRecords : (accounts.map ChildWorkAccount.records).sum ≤ rows)
    (hChild : ∀ a ∈ accounts, a.startupWork ≤ loadRate*a.creationRecords ∧
      (a.deletions = 0 → a.deletionWork = 0) ∧ a.deletionWork ≤ eraseRate*(a.deletions+1))
    (root : rootWork ≤ rootRate*(rows+frames))
    (admin : administrative ≤ adminRate*(rows+frames))
    (charge : total ≤ rootWork+administrative+(accounts.map ChildWorkAccount.work).sum),
    total ≤ (rootRate+adminRate+max loadRate (2*eraseRate))*(rows+frames)) ∧
  (∀ {roots administrative loads erases slots index : ℕ} (allocated : index < slots),
    (SchedulerPrefixCharge.after_first_frame roots administrative loads erases slots).accounts[index]? =
      some (⟨0,0,0,0⟩ : ChildWorkAccount)) ∧
  (∀ {rootRate administrativeRate loadRate eraseRate rows sourceWork frames total : ℕ}
    (prefixCharge : SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate rows sourceWork frames total),
    total ≤ (rootRate+administrativeRate+max loadRate (2*eraseRate))*(rows+sourceWork+frames)) ∧
  (∀ (edits : List PieceEdit),
    edits.countP PieceEdit.creates ≤ (edits.map pieceEditRecords).sum) ∧
  (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    edits.countP PieceEdit.creates ≤ rows.length) ∧
  (∀ {prior next retired kept fresh : Finset ℕ}
    {deletions : ℕ} (hRetired : retired ⊆ prior) (hDisjoint : Disjoint retired kept)
    (hNext : next ⊆ kept ∪ fresh) (hDeleted : (prior \ next).card ≤ deletions),
    retired.card ≤ fresh.card + deletions) ∧
  (∀ {n m : ℕ} {G H : Graph} {msg : EncodedUpdate}
    (h : deliver n m 0 false G msg = some H),
    (graphIDs G \ graphIDs H).card ≤ 1) ∧
  (∀ {L E D F rows decomposerWork total : ℝ}
    {j a δ : ℕ} (hL : 1 ≤ L) (hE : 1 ≤ E) (hF : 0 ≤ F)
    (hRows : rows ≤ D * (j + 1) * L ^ 19)
    (hDecomposer : decomposerWork ≤ D * (j + 1) * L ^ 19)
    (hTotal : total ≤ F * L ^ δ * E ^ a * (rows + decomposerWork + (j + 1))),
    total ≤ F * (2 * D + 1) * (j + 1) * L ^ (19 + δ) * E ^ a) := by sorry

end AdaptiveRefresh.Main.Reduction
