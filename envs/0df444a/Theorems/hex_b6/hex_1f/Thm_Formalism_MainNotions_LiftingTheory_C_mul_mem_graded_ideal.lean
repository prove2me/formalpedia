-- Prove2me | Theorems.hex_b6.hex_1f.Thm_Formalism_MainNotions_LiftingTheory_C_mul_mem_graded_ideal
-- name    : Formalism.MainNotions.LiftingTheory.C_mul_mem_graded_ideal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:15:33.224129+00:00
-- url     : https://prove2.me/theorems/b61fa9ab-75c1-5c52-b818-6fa002c9841f
-- title:
--   Lifting Theory: C mul mem graded ideal
-- statement:
--   The Lifting Theory construction uses the C mul mem graded ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3228-L3235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3228-L3235

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.MainNotions.LiftingTheory.C_mul_mem_graded_ideal (ϖ : O) (k : ℕ) (f : PowerSeries O) (hf : f ∈ gradedIdeal ϖ k) :
    C ϖ * f ∈ gradedIdeal ϖ (k + 1) := by sorry
