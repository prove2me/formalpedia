-- Prove2me | Theorems.hex_a4.hex_0b.Thm_GlobalTheory_CanTh_l2_canTh_eq_inv_sqrt_two_pow_mul_det_im
-- name    : GlobalTheory.CanTh.l2_canTh_eq_inv_sqrt_two_pow_mul_det_im
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:35:52.250686+00:00
-- url     : https://prove2.me/theorems/a40b7996-3c1e-5db3-a650-febba83fb6de
-- title:
--   Can Th: l2 can Th eq inv sqrt two pow mul det im
-- statement:
--   The Can Th construction uses the l2 can Th eq inv sqrt two pow mul det im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/L2CanThEqInvSqrtTwoPowMulDetIm.lean#L213-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/L2CanThEqInvSqrtTwoPowMulDetIm.lean#L213-L233

import Mathlib
import Definitions.hex_bc.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CubeIcoMeas
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L2CanThEqInvSqrtTwoPowMulDetIm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
open GlobalTheory GlobalTheory.CanTh
noncomputable section
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
variable (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
  (φ : EuclideanSpace ℂ (Fin g) ≃ₗ[ℂ] (Fin g → ℂ))
variable (hφ : ∀ v w, Hf v w = hermForm (imInv τ) (φ v) (φ w))
variable (a b : Fin g → ℝ)

theorem GlobalTheory.CanTh.l2_canTh_eq_inv_sqrt_two_pow_mul_det_im : (torus hs hp φ hφ a b).l2 1 (fun v => canTh τ a b (φ v)) =
    (Real.sqrt (2 ^ g * (τ.map Complex.im).det))⁻¹ := by sorry
