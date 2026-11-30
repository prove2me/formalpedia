-- Prove2me | Theorems.hex_79.hex_14.Thm_Formalism_MainNotions_LiftingTheory_pow_le_graded_ideal
-- name    : Formalism.MainNotions.LiftingTheory.pow_le_graded_ideal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:23:30.553377+00:00
-- url     : https://prove2.me/theorems/7914aa78-2e0a-4c1a-96a9-9d4f7f60edbf
-- title:
--   Lifting Theory: pow le graded ideal
-- statement:
--   The Lifting Theory construction uses the pow le graded ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3249-L3262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3249-L3262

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

theorem Formalism.MainNotions.LiftingTheory.pow_le_graded_ideal (ϖ : O) (k : ℕ) :
    (Ideal.span {C ϖ, X} : Ideal (PowerSeries O)) ^ k ≤ gradedIdeal ϖ k := by sorry
