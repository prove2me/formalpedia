-- Prove2me | Theorems.hex_d9.hex_07.Thm_Formalism_MainNotions_CrystallineLiftingInputs_C_pow_dvd
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.C_pow_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:23:00.776252+00:00
-- url     : https://prove2.me/theorems/d9073d4c-18ff-4811-a6f2-65a6845452c9
-- title:
--   Crystalline Lifting Inputs: C pow dvd
-- statement:
--   The Crystalline Lifting Inputs construction uses the C pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L93-L101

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

theorem Formalism.MainNotions.CrystallineLiftingInputs.C_pow_dvd {O : Type} [CommRing O] {l : ℕ} {ϖ : O} {e t c : ℕ}
    (h : Associated (l : O) (ϖ ^ e)) (ht : t ≤ e * c) :
    PowerSeries.C (ϖ ^ t) ∣ ((l : ℕ) : PowerSeries O) ^ c := by sorry
