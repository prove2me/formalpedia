-- Prove2me | Theorems.hex_7a.hex_e3.Thm_Formalism_MainNotions_LeviCoordinates_cu_fine_of_core
-- name    : Formalism.MainNotions.LeviCoordinates.cu_fine_of_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:20:07.751623+00:00
-- url     : https://prove2.me/theorems/7ae39dc8-1321-5994-a048-2f048500c901
-- title:
--   Levi Coordinates: cu fine of core
-- statement:
--   The Levi Coordinates construction uses the cu fine of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReducedFacts.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReducedFacts.lean#L105-L109

import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkbLeOneAddSq
import Definitions.hex_18.hex_ad.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkpCoefCont
import Definitions.hex_b3.hex_e4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReducedFacts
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
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cu_fine_of_core (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (h : cu.Core X) : cu.Fine X := by sorry
