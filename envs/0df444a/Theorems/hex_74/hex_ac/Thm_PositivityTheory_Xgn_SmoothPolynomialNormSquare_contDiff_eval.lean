-- Prove2me | Theorems.hex_74.hex_ac.Thm_PositivityTheory_Xgn_SmoothPolynomialNormSquare_contDiff_eval
-- name    : PositivityTheory.Xgn.SmoothPolynomialNormSquare.contDiff_eval
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:59:00.061238+00:00
-- url     : https://prove2.me/theorems/74accd8b-9568-5158-b30c-4c2844d28988
-- title:
--   Smooth Polynomial Norm Square: cont Diff eval
-- statement:
--   The Smooth Polynomial Norm Square construction uses the cont Diff eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/PolynomialNormSquareSmooth.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/PolynomialNormSquareSmooth.lean#L11-L22

import Mathlib
import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_c8.hex_0c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PolynomialNormSquareSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SmoothPolynomialNormSquare

theorem PositivityTheory.Xgn.SmoothPolynomialNormSquare.contDiff_eval (σ : Type) [Fintype σ] (p : MvPolynomial σ ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : σ → ℂ => MvPolynomial.eval z p) := by sorry
