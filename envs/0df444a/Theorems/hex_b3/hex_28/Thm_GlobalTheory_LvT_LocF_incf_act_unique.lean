-- Prove2me | Theorems.hex_b3.hex_28.Thm_GlobalTheory_LvT_LocF_incf_act_unique
-- name    : GlobalTheory.LvT.LocF.incf_act_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:40:52.380135+00:00
-- url     : https://prove2.me/theorems/b3283603-4a41-5345-8868-63325382e98d
-- title:
--   Loc F: incf act unique
-- statement:
--   The Loc F construction uses the incf act unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L156-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L156-L161

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open GlobalTheory.LvT.LocF
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}

theorem GlobalTheory.LvT.LocF.incf_act_unique {g : GL (Fin n) Lc.K} {p a b : PP Lc n} (ha : p.IsAct g a) (hb : p.IsAct g b) : a = b := by sorry
