-- Prove2me | Theorems.hex_80.hex_bb.Thm_Formalism_L2_FormalSeriesBounds_AltInv_intC_prod
-- name    : Formalism.L2.FormalSeriesBounds.AltInv.intC_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T00:19:29.169107+00:00
-- url     : https://prove2.me/theorems/80bb4eac-a15d-4408-8030-a091a65adcbe
-- title:
--   Alt Inv: int C prod
-- statement:
--   The Alt Inv construction uses the int C prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/AltInv.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/AltInv.lean#L55-L57

import Mathlib
import Definitions.hex_b2.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_AltInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.AltInv
variable {C : Type*} [Field C] (v : AddValuation C (WithTop ℝ))
variable {v}

theorem Formalism.L2.FormalSeriesBounds.AltInv.intC_prod {ι : Type*} (s : Finset ι) {f : ι → C} (h : ∀ i ∈ s, IntC v (f i)) :
    IntC v (∏ i ∈ s, f i) := by sorry
