-- Prove2me | Theorems.hex_b0.hex_ce.Thm_Formalism_MainNotions_LeviCoordinates_kernel_conditions_iff_without_regular_rep
-- name    : Formalism.MainNotions.LeviCoordinates.kernel_conditions_iff_without_regular_rep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:21:13.845944+00:00
-- url     : https://prove2.me/theorems/b0ce72fd-f4cd-54bc-b868-66d94f1cb4be
-- title:
--   Levi Coordinates: kernel conditions iff without regular rep
-- statement:
--   The Levi Coordinates construction uses the kernel conditions iff without regular rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelConditionsIffWithoutRegularRep.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelConditionsIffWithoutRegularRep.lean#L53-L56

import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_83.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrRightOfFinite
import Definitions.hex_44.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelConditionsIffWithoutRegularRep
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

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

theorem Formalism.MainNotions.LeviCoordinates.kernel_conditions_iff_without_regular_rep (n₀ : ℕ) (A C cb c₁ A₂ cε C₁ : ℝ) :
    StepsC'' n₀ A C cb c₁ A₂ cε C₁ ↔ KernelDiagonalVolumeModulusConditions n₀ A C cb c₁ A₂ cε C₁ := by sorry
