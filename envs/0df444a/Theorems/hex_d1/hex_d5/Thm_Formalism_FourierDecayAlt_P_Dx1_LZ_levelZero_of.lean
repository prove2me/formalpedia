-- Prove2me | Theorems.hex_d1.hex_d5.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_levelZero_of
-- name    : Formalism.FourierDecayAlt.P.Dx1.LZ.levelZero_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:43:40.411602+00:00
-- url     : https://prove2.me/theorems/d1d5ec7c-f265-40ca-90e4-356bb87b3388
-- title:
--   LZ: level Zero of
-- statement:
--   The LZ construction uses the level Zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L712-L737
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L712-L737

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section

theorem Formalism.FourierDecayAlt.P.Dx1.LZ.levelZero_of (hSN : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (k r : ℕ)
    (z z' : Fin (2 * r + k + 1) → ℂ), inWb k r z → inWb k r z' → ∀ (F : B.Mat k r → E) (γ : B.Mat k r),
      sliceAt k r z z' F [] γ = F γ) : LevelZero := by sorry
