-- Prove2me | Theorems.hex_97.hex_da.Thm_Formalism_MainNotions_LiftingTheory_graded_ideal_le_pow
-- name    : Formalism.MainNotions.LiftingTheory.graded_ideal_le_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:15:33.046759+00:00
-- url     : https://prove2.me/theorems/97da40e5-6488-5122-8c78-1800476ab0b5
-- title:
--   Lifting Theory: graded ideal le pow
-- statement:
--   The Lifting Theory construction uses the graded ideal le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3271-L3289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3271-L3289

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

theorem Formalism.MainNotions.LiftingTheory.graded_ideal_le_pow (ϖ : O) (k : ℕ) :
    gradedIdeal ϖ k ≤ (Ideal.span {C ϖ, X} : Ideal (PowerSeries O)) ^ k := by sorry
