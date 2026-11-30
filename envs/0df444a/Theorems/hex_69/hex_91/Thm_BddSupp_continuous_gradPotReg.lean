-- Prove2me | Theorems.hex_69.hex_91.Thm_BddSupp_continuous_gradPotReg
-- name    : BddSupp.continuous_gradPotReg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:36.500969+00:00
-- url     : https://prove2.me/theorems/6991361a-56f2-53e8-bcd4-e94b45f8efd0
-- title:
--   Bdd Supp: continuous grad Pot Reg
-- statement:
--   The Bdd Supp construction uses the continuous grad Pot Reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5413-L5426
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5413-L5426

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

theorem BddSupp.continuous_gradPotReg (hf : BddSupp f M ρ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (gradPotReg ε f) := by sorry
