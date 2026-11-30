-- Prove2me | Theorems.hex_63.hex_68.Thm_BddSupp_hasFDerivAt_logPotReg
-- name    : BddSupp.hasFDerivAt_logPotReg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:24.590387+00:00
-- url     : https://prove2.me/theorems/636818ba-6f20-5e6e-8f7c-391f7b420ea4
-- title:
--   Bdd Supp: has FDeriv At log Pot Reg
-- statement:
--   The Bdd Supp construction uses the has FDeriv At log Pot Reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5261-L5281
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5261-L5281

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}

theorem BddSupp.hasFDerivAt_logPotReg (hf : BddSupp f M ρ) {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    HasFDerivAt (logPotReg ε f) (gradPotReg ε f w) w := by sorry
