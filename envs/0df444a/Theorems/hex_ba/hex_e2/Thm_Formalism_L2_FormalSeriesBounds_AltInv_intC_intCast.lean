-- Prove2me | Theorems.hex_ba.hex_e2.Thm_Formalism_L2_FormalSeriesBounds_AltInv_intC_intCast
-- name    : Formalism.L2.FormalSeriesBounds.AltInv.intC_intCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T00:19:33.459799+00:00
-- url     : https://prove2.me/theorems/bae2e226-9742-41bd-ae77-99159162a0c4
-- title:
--   Alt Inv: int C int Cast
-- statement:
--   The Alt Inv construction uses the int C int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/AltInv.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/AltInv.lean#L44-L51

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

theorem Formalism.L2.FormalSeriesBounds.AltInv.intC_intCast (n : ℤ) : IntC v (n : C) := by sorry
