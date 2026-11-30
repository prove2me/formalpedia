-- Prove2me | Theorems.hex_d5.hex_1e.Thm_FairSelling_PhaseTPS_pstep_assign_any
-- name    : FairSelling.PhaseTPS.pstep_assign_any
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:32:11.041415+00:00
-- url     : https://prove2.me/theorems/d51e3c34-c98d-4ca3-b51f-4fae444d4408
-- title:
--   Phase TPS: pstep assign any
-- statement:
--   **Handing a package to an agent, in either case.**  If the agent carries no shared good the
--   bookkeeping of `pstep_assign` applies; otherwise the release is the assumed
--   `PCarrierReassign`, the one step of this (superseded) bookkeeping that could not be proved.
--
--   Source: https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxPhaseStep.lean#L523-L550
-- source:
--   https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxPhaseStep.lean#L523-L550

import Mathlib
import Definitions.hex_35.hex_45.Def_RequestProject_TPSSefxPhase
import Definitions.hex_1b.hex_6b.Def_RequestProject_TPSSefxStep
import Definitions.hex_6a.hex_91.Def_RequestProject_TPSSefxPhaseStep
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.PhaseTPS
open ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)

theorem FairSelling.PhaseTPS.pstep_assign_any (hcarrier : PCarrierReassign v p eps)
    (hn : 0 < n) (hp : ∀ g, 0 ≤ p g) (heps : 0 ≤ eps)
    {s : PStage G n} (hs : s.Good v p eps) {k : Fin n}
    {S S₀own S₀ext : Finset G}
    (hSpool : S ⊆ s.pool) (hOpool : S₀own ⊆ s.pool) (hEpool : S₀ext ⊆ s.pool)
    (hSO : Disjoint S S₀own) (hSE : Disjoint S S₀ext) (hOE : Disjoint S₀own S₀ext)
    {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hfin : q + r ≤ s.bank + (s.cash k + s.resv k - ∑ g ∈ s.own k, p g)
              + (∑ g ∈ S₀own, p g) + ∑ g ∈ S₀ext, p g)
    (hself : ∑ g ∈ S₀own, p g ≤ q + r)
    (hpure : (∀ g ∈ S₀ext, PureGood v p (insert k s.served) g) ∨
      (S = ∅ ∧ S₀own = ∅ ∧ r = 0 ∧ ∃ g0, S₀ext = {g0} ∧ q ≤ p g0))
    (hclaim : s.req v p eps k ≤ vbarSum (v k) p S + q)
    (hkeep : ∀ g ∈ S, p g ≤ v k g)
    (hsafenew : ∀ j, j ≠ k → (vbarSum (v j) p S + q ≤ s.req v p eps j) ∨
      (q = 0 ∧ ∀ g ∈ S, vbarSum (v j) p (S \ {g}) + p g ≤ s.req v p eps j))
    (hcostnew : ∀ j, j ∉ insert k s.served →
      truncBundle (v j) p (TPS n (v j) p) S + q + r
        + ∑ g ∈ S₀own, saleLoss (v j) p (TPS n (v j) p) g ≤ 2 * GeneralTPS.thr v p j) :
    ∃ s' : PStage G n, s'.Good v p eps ∧
      (s.served.card < s'.served.card ∨
        (s.served.card = s'.served.card ∧ s.total v p + eps ≤ s'.total v p)) := by sorry
