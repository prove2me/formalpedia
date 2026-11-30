-- Prove2me | Theorems.hex_bd.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_TypAr_ge_lpow
-- name    : Formalism.L2.FormalSeriesBounds.TypAr.ge_lpow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:53:56.112176+00:00
-- url     : https://prove2.me/theorems/bdfb67d9-8fdc-5baf-9813-e0e68811b946
-- title:
--   Typ Ar: ge lpow
-- statement:
--   The Typ Ar construction uses the ge lpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePTyp.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePTyp.lean#L16-L23

import Definitions.hex_e4.hex_44.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllSet
import Definitions.hex_2b.hex_fd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePTyp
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.TypAr
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.TypAr.ge_lpow (k : ℕ) : V.Ge (k : ℝ) ((V.l : C) ^ k) := by sorry
