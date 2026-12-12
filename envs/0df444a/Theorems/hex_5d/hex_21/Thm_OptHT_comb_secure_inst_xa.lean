-- Prove2me | Theorems.hex_5d.hex_21.Thm_OptHT_comb_secure_inst_xa
-- name    : OptHT.comb_secure_inst_xa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T22:56:38.819848+00:00
-- url     : https://prove2.me/theorems/5d21bfcb-be98-5343-a1d4-f030f1f8d18a
-- title:
--   CombHT security at a concrete instance, build-trace-adaptive adversaries
-- statement:
--   . `OptHT.comb_secure_inst` (same instance record, sub-table hypotheses,
--   machine, fuel, stash sizes, error `n²·ℓ^(-ℓ/2)`) with the conclusion `HTSecureXA` instead of `HTSecureX`.
--   Non-vacuity: the hypotheses are exactly those of the published `comb_secure_inst`, which the final file
--   discharges at the concrete instance `mkInp` from P1/P2.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Section 8 (CombHT), Section 9 (use inside the ORAM)

import Mathlib
import Definitions.hex_4f.hex_5a.Def_OblivHTSpec
import Definitions.hex_9e.hex_cc.Def_CombHT
import Definitions.hex_89.hex_1b.Def_OblivHTXA
import Definitions.hex_f5.hex_fb.Def_CombHTXA

-- Rationale: adaptive CombHT security at the concrete parameter instance, consumed by comb_ht_xa.

set_option autoImplicit false

namespace OptHT

open OblivRAM OblivHT OblivHT2
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.ExtG CombX.OutM CombX.Look
  CombX.RouteAll CombX.CombSIn CombX.CopyORP CombX.Compact CombX.RDLoop CombX.Place CombX.LkJunk
  CombX.Ctl CombX.BadG OblivRAMLib2.Retag CombX.R2Q CombX.Close140A CombX.Params CombX.Load
open OblivCircuit (uprob)
open CombX CombX.R2Inst OblivHTXA
open CombXA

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
/-- **CombHT security against build-trace-adaptive lookups at a parameter instance.**
`OptHT.comb_secure_inst` with the conclusion `HTSecureX` replaced by `HTSecureXA`
(`Def_OblivHTXA`): same instance record `d`, same sub-table hypotheses, same machine, fuel, stash
sizes and error `n²·ℓ^(-ℓ/2)`. -/
theorem comb_secure_inst_xa (hl : 64 ≤ d.l) (hln : d.l ^ 11 ≤ d.n)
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
    HTSecureXA d.n d.m d.m (gM (PO d.o) dn (cmOf d.o) d.o.Sm (ctlO d.o)) (1 + F100 d.g)
      ((d.n : ℝ) ^ 2 * ((d.l : ℝ) ^ ((d.l : ℝ) / 2))⁻¹) := by
  sorry

end OptHT
