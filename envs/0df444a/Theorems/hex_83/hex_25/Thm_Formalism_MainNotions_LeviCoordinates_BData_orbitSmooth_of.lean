-- Prove2me | Theorems.hex_83.hex_25.Thm_Formalism_MainNotions_LeviCoordinates_BData_orbitSmooth_of
-- name    : Formalism.MainNotions.LeviCoordinates.BData.orbitSmooth_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:13.396393+00:00
-- url     : https://prove2.me/theorems/83251529-0854-5542-bde2-0885bb3b5898
-- title:
--   BData: orbit Smooth of
-- statement:
--   The BData construction uses the orbit Smooth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/SmoothVectorsTranslateUnitary.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/SmoothVectorsTranslateUnitary.lean#L69-L70

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_2d.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SmoothVectorsTranslateUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}

theorem Formalism.MainNotions.LeviCoordinates.BData.orbitSmooth_of (hX : X.Hyp) (hw : X.LowSmooth) : X.OrbitSmooth := by sorry
