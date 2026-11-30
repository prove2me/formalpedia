-- Prove2me | Theorems.hex_8b.hex_a5.Thm_Formalism_MainNotions_LiftingTheory_hstr_eval_mem
-- name    : Formalism.MainNotions.LiftingTheory.hstr_eval_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:16:04.992864+00:00
-- url     : https://prove2.me/theorems/8ba5b356-f54a-5041-bef9-5456c586c01e
-- title:
--   Lifting Theory: hstr eval mem
-- statement:
--   The Lifting Theory construction uses the hstr eval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3398-L3405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3398-L3405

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (O : Type) [CommRing O] (n p : ℕ)
variable {O n p}

theorem Formalism.MainNotions.LiftingTheory.hstr_eval_mem (i : ZMod n) (k : ℕ) {a : LetA O n} (ha : a ∈ hstrI O n p ^ k) :
    a i ∈ hstrI₀ O p ^ k := by sorry
