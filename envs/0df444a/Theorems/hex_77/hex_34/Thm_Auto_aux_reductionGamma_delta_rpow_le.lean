-- Prove2me | Theorems.hex_77.hex_34.Thm_Auto_aux_reductionGamma_delta_rpow_le
-- name    : Auto.aux_reductionGamma_delta_rpow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:55.893307+00:00
-- url     : https://prove2.me/theorems/7734f675-b75e-4fb9-87e4-b6092e496806
-- title:
--   Auto: aux reduction Gamma delta rpow le
-- statement:
--   The positive-terms delta factor is controlled by the dyadic Gaussian
--   expansion weight budget.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6472-L6530
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6472-L6530

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reductionGamma_delta_rpow_le {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    Real.rpow (geometricDelta (aux_reductionGamma hn D h w b hb m) : ℝ)
      (2 - (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1)) ≤
      16 * Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ))
        (2 - (2 : ℝ) ^ ((2 : ℤ) - (n : ℤ) + 1)) := by sorry
