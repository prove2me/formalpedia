-- Prove2me | Theorems.hex_c1.hex_d9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_pow_l_close
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKey.pow_l_close
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:32:50.725685+00:00
-- url     : https://prove2.me/theorems/c1d9ec36-a4da-5691-a797-4ef9161abc0b
-- title:
--   Row Tie PKey: pow l close
-- statement:
--   The Row Tie PKey construction uses the pow l close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyDelta.lean#L67-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyDelta.lean#L67-L109

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_ef.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
open RowTiePE0
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.RowTiePKey.pow_l_close {s t : C} (hs : V.Ge 0 s) (ht : V.Ge 0 t) {r : ℝ} (hr : 0 ≤ r) (h : V.Ge r (s - t)) :
    V.Ge (r + min 1 r) (s ^ V.l - t ^ V.l) := by sorry
