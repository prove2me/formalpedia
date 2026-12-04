-- Prove2me | Theorems.hex_77.hex_92.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_exists_test_bump
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.exists_test_bump
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:21:16.401517+00:00
-- url     : https://prove2.me/theorems/7792f44e-0ff8-51ad-92ba-5bc22321feb3
-- title:
--   NDG: exists test bump
-- statement:
--   The NDG construction uses the exists test bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNormDegGBetaInfAbs.lean#L132-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNormDegGBetaInfAbs.lean#L132-L146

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

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.exists_test_bump {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ∃ w : ℝ → ℝ, IsTest w ∧ (∫ x, w x) = 1 ∧ (∀ x, 0 ≤ w x) ∧ ∀ x, w x ≠ 0 → dist x 1 < ρ := by sorry
