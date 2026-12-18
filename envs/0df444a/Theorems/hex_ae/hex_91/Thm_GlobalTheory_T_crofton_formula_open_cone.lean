-- Prove2me | Theorems.hex_ae.hex_91.Thm_GlobalTheory_T_crofton_formula_open_cone
-- name    : GlobalTheory.T.crofton_formula_open_cone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:47:14.541356+00:00
-- url     : https://prove2.me/theorems/ae910cec-b71e-5617-bb7b-795ce7ec10ec
-- title:
--   T: crofton formula open cone
-- statement:
--   The T construction uses the crofton formula open cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CroftonFormulaOpenConeStatement.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CroftonFormulaOpenConeStatement.lean#L13-L20

import Mathlib
import Definitions.hex_fd.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaOpenCone
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_5d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HausdorffConeBallMeasureStatement
import Definitions.hex_bc.hex_14.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BallAverageFibreCountStatement
import Definitions.hex_ee.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AeFibrePointsCardEqDegreeStatement
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFiniteStatement
import Definitions.hex_a5.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaOpenConeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.crofton_formula_open_cone : ∀ (n e δ : ℕ) (h : HermNorm n) (W : Ideal (MvPolynomial (Fin n) ℂ))
  (f : MvPolynomial (Fin (e + 1) × Fin n) ℂ), IsProjPrime W → IsChowForm W (e + 1) f → IsMultiHomog δ f →
  ∀ A : Set (EuclideanSpace ℂ (Fin n)), IsOpen A → IsScaleStable A →
    planeMass n e * ∫⁻ π : Fin (e + 1) → Fin n → ℂ, matGauss π *
        cntOver (coneSet h W ∩ A) π (firstCoordVec (e + 1)) =
      gaussM (e + 1) n Set.univ *
        (Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)) {y : EuclideanSpace ℂ (Fin n) | ‖y‖ < 1 ∧ y ∈ coneSet h W ∩ A} := by sorry
