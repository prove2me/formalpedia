-- Prove2me | Theorems.hex_88.hex_54.Thm_OptHT_comb_secure_inst
-- name    : OptHT.comb_secure_inst
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T12:31:24.249829+00:00
-- url     : https://prove2.me/theorems/8854b348-d601-54eb-bda3-55e23d5683ed
-- title:
--   CombHT security at a concrete regime-R2 instance (HTSecureX)
-- statement:
--   (step 3). For an instance record `d : Inp w` in regime R2 (`64 ≤ ℓ`,
--   `ℓ^11 ≤ n`, `mb ∈ {2(ℓ+1), 0}`, `32n ≤ 2^w`, `2^1200 ≤ 2^w`, budgets `< 2^(2w)`, `18n + B ≤ C`) whose
--   three sub-machines meet `CuckooSpec` / `BinSpec` / `CuckooSpec` retagged at `(τ,2)`, `(τ,4)`, `(τ,6)`
--   with stash parameter `ℓ`, never query at `x 1 = 1`, and keep their spec traces inside their regions and
--   budgets, the CombHT outer machine is `HTSecureX` (simulation security with exported stashes of `4(ℓ+1)`
--   slots) with fuel `1 + F100` and error `n²·ℓ^(-ℓ/2)`. The record `d` carries `hORP : PerfORAM.ORPStmt` (a perfect ORP circuit exists), which the final file proves from the
--   accepted `OptCompact.distribution`. Non-vacuity: these hypotheses are exactly the ones
--   discharged in the final `comb_ht_x` file from P1/P2 at the concrete instance `mkInp`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Section 8 (Theorem 8.8, CombHT); intermediate lemma of the comb_ht_x proof

import Mathlib
import Definitions.hex_4f.hex_5a.Def_OblivHTSpec
import Definitions.hex_9e.hex_cc.Def_CombHT

-- Rationale: CombHT security at the concrete parameter instance (composite security from the white-box sub-table interfaces), consumed by comb_ht_x.

set_option autoImplicit false

namespace OptHT

open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.ExtG CombX.OutM CombX.Look
  CombX.RouteAll CombX.CombSIn CombX.CopyORP CombX.Compact CombX.RDLoop CombX.Place CombX.LkJunk
  CombX.Ctl CombX.BadG OblivRAMLib2.Retag CombX.R2Q CombX.Close140A CombX.Params CombX.Load
open OblivCircuit (uprob)
open CombX CombX.R2Inst

variable {w : ℕ}
variable (d : Inp w)
  {jP sP : ℕ}
  {RepP : Oracle w → (Fin (d.n - d.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (d.n - d.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (d.n - d.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  {jB s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin d.μ) → Equiv.Perm Λ}
  {lay : (Fin d.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin d.μ)}
  {stp : (Fin d.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin d.mb → Option (Fin d.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin d.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin d.μ)) → (Fin d.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {teB : Trace} {LTB : OblivHTSpec.Bins jB → Trace}
  {jC sC : ℕ} {RepC : Oracle w → (Fin (d.B * d.mb) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (d.B * d.mb) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (d.B * d.mb))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}

open Classical in
/-- **CombHT security at a parameter instance.** For an instance record `d : Inp w` with
`64 ≤ ℓ`, `ℓ^11 ≤ n`, `mb ∈ {2(ℓ+1), 0}`, `32 n ≤ 2^w`, `2^1200 ≤ 2^w`, budgets `C, Cl < 2^w·2^w`
and `18 n + B ≤ C`, whose three sub-machines (overflow pile, bins, merged stash) meet the white-box
interfaces `CuckooSpec` / `BinSpec` / `CuckooSpec` retagged at `(τ, 2)`, `(τ, 4)`, `(τ, 6)` with
stash parameter `ℓ`, never query with `x 1 = 1` (`NoQ1`), and whose spec traces stay inside their
memory regions and length budgets (`hb`, `hcn`, `hbL`), the CombHT outer machine
`gM (PO d.o) dn (cmOf d.o) d.o.Sm (ctlO d.o)` is `HTSecureX` with fuel `1 + F100 d.g`, exported
stashes of `m = 4(ℓ+1)` slots each, and error `n² · ℓ^(-ℓ/2)`. -/
theorem comb_secure_inst (hl : 64 ≤ d.l) (hln : d.l ^ 11 ≤ d.n)
    (hmb : d.mb = 2 * (d.l + 1) ∨ d.mb = 0)
    (hw : 16 ≤ w) (hnw : 32 * d.n ≤ 2 ^ w) (hW : 2 ^ 1200 ≤ 2 ^ w)
    (hC : d.C < 2 ^ w * 2 ^ w) (hCl : d.Cl < 2 ^ w * 2 ^ w) (hR : 18 * d.n + d.B ≤ d.C)
    (SP : OblivHTSpec.CuckooSpec d.MP (fun O => O ∘ tagF d.τ 2) d.fuP jP d.m d.l RepP StP tbP
      teP LTP)
    (S : OblivHTSpec.BinSpec d.MB (fun O => O ∘ tagF d.τ 4) d.fuB jB d.mb d.l L Λ act lay stp ν
      Z κE θ' Rep teB LTB)
    (SC0 : OblivHTSpec.CuckooSpec d.MC (fun O => O ∘ tagF d.τ 6) d.fuC0 jC d.m d.l RepC StC tb
      teC LTC)
    (hQP : NoQ1 d.MP) (hQB : NoQ1 d.MB) (hQC : NoQ1 d.MC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < d.SpP) (haB : ∀ b, ∀ e ∈ LTB b, e.2 < d.st)
    (haC : ∀ c, ∀ e ∈ LTC c, e.2 < d.SpC)
    (hbL : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ d.Cl)
    (htP : ∀ a ∈ teP, a.2 < d.SpP) (htB : ∀ a ∈ teB, a.2 < d.st) (htC : ∀ a ∈ teC, a.2 < d.SpC)
    (hcn : teP.length + d.B * teB.length + teC.length + K330 d.e < d.C)
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < d.st) ∧ tr.length ≤ TB)
    (htbP : ∀ e ∈ tbP, e.2 < d.SpP) (htb : ∀ e ∈ tb, e.2 < d.SpC)
    (hb : c1 d.g + 2 * (ccTC w d.n).cost + KRD d.g + tbP.length + d.B * TB +
      2 * (2 * (3 * d.NC)) + tb.length + K200 d.g < d.C)
    (hjP : jP ≤ w) (hmP : 16 * (d.n - d.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hmB : 16 * d.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hmC : 16 * (d.B * d.mb) ≤ 2 ^ jC) :
    HTSecureX d.n d.m d.m (gM (PO d.o) dn (cmOf d.o) d.o.Sm (ctlO d.o)) (1 + F100 d.g)
      ((d.n : ℝ) ^ 2 * ((d.l : ℝ) ^ ((d.l : ℝ) / 2))⁻¹) := by
  sorry

end OptHT
