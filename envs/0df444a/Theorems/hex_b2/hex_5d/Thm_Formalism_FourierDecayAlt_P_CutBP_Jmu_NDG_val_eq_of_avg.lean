-- Prove2me | Theorems.hex_b2.hex_5d.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_val_eq_of_avg
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.val_eq_of_avg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:22:02.343123+00:00
-- url     : https://prove2.me/theorems/b25d97fa-899a-5fd1-95c0-5230877741a6
-- title:
--   NDG: val eq of avg
-- statement:
--   The NDG construction uses the val eq of avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNormDegGBetaInfAbs.lean#L190-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNormDegGBetaInfAbs.lean#L190-L205

import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Definitions.hex_85.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGBetaInfAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Formalism.FourierDecayAlt.B
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.val_eq_of_avg [SFinite μ] {β : ℝ × ℝ → ℂ} (hβ : ContinuousOn β Quad) {la la' : X → ℝ}
    (hl : Measurable la) (hl' : Measurable la') {Φ : X → ℂ} (hΦ : Integrable Φ μ)
    (hA : ∀ w₁ w₂ : ℝ → ℝ, IsTest w₁ → IsTest w₂ →
      ∫ τ : ℝ × ℝ, ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * β τ = ∫ p, om w₁ (la p) * om w₂ (-la' p) * Φ p ∂μ) :
    β (1, 1) = ∫ p, bxi la la' (1, 1) p * Φ p ∂μ := by sorry
