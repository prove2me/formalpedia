-- Prove2me | Theorems.hex_8a.hex_4d.Thm_Formalism_MainNotions_LiftingTheory_hstr_p_mem
-- name    : Formalism.MainNotions.LiftingTheory.hstr_p_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:21.845501+00:00
-- url     : https://prove2.me/theorems/8a4d98cb-ac55-53d3-9bd5-c66ca38dd648
-- title:
--   Lifting Theory: hstr p mem
-- statement:
--   The Lifting Theory construction uses the hstr p mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3407-L3411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3407-L3411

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

theorem Formalism.MainNotions.LiftingTheory.hstr_p_mem : ((p : ℕ) : LetA O n) ∈ hstrI O n p := by sorry
