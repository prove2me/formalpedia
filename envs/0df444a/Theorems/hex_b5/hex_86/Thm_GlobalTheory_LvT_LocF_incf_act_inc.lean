-- Prove2me | Theorems.hex_b5.hex_86.Thm_GlobalTheory_LvT_LocF_incf_act_inc
-- name    : GlobalTheory.LvT.LocF.incf_act_inc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:40:47.061944+00:00
-- url     : https://prove2.me/theorems/b5868eaa-4491-55ee-901e-5980d66b965d
-- title:
--   Loc F: incf act inc
-- statement:
--   The Loc F construction uses the incf act inc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L163-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L163-L172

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

theorem GlobalTheory.LvT.LocF.incf_act_inc {g : GL (Fin n) Lc.K} {p p₁ a a₁ : PP Lc n} (ha : p.IsAct g a) (ha₁ : p₁.IsAct g a₁)
    (h : p.Inc p₁) : a.Inc a₁ := by sorry
