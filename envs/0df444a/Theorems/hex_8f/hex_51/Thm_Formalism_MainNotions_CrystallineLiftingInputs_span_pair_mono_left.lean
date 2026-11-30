-- Prove2me | Theorems.hex_8f.hex_51.Thm_Formalism_MainNotions_CrystallineLiftingInputs_span_pair_mono_left
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.span_pair_mono_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:17:27.134655+00:00
-- url     : https://prove2.me/theorems/8f51d382-dc64-5c89-9f92-dc84f241082d
-- title:
--   Crystalline Lifting Inputs: span pair mono left
-- statement:
--   The Crystalline Lifting Inputs construction uses the span pair mono left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L23-L27

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
variable {R : Type} [CommRing R]

theorem Formalism.MainNotions.CrystallineLiftingInputs.span_pair_mono_left {a a' f x : R} (h : a' ∣ a) (hx : x ∈ Ideal.span {a, f}) :
    x ∈ Ideal.span {a', f} := by sorry
