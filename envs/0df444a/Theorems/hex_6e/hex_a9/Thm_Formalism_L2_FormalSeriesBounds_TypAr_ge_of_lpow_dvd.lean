-- Prove2me | Theorems.hex_6e.hex_a9.Thm_Formalism_L2_FormalSeriesBounds_TypAr_ge_of_lpow_dvd
-- name    : Formalism.L2.FormalSeriesBounds.TypAr.ge_of_lpow_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:53:52.698189+00:00
-- url     : https://prove2.me/theorems/6ea9e222-1cac-5b4f-bf17-b599c31b7be9
-- title:
--   Typ Ar: ge of lpow dvd
-- statement:
--   The Typ Ar construction uses the ge of lpow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePTyp.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePTyp.lean#L25-L28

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

theorem Formalism.L2.FormalSeriesBounds.TypAr.ge_of_lpow_dvd {k m : ℕ} (h : V.l ^ k ∣ m) : V.Ge (k : ℝ) (m : C) := by sorry
