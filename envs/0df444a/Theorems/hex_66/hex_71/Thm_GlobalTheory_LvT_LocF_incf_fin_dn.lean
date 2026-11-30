-- Prove2me | Theorems.hex_66.hex_71.Thm_GlobalTheory_LvT_LocF_incf_fin_dn
-- name    : GlobalTheory.LvT.LocF.incf_fin_dn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:40:53.07942+00:00
-- url     : https://prove2.me/theorems/6671ec77-f24b-5bf6-a828-2a46a7f72b0d
-- title:
--   Loc F: incf fin dn
-- statement:
--   The Loc F construction uses the incf fin dn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L140-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L140-L154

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

theorem GlobalTheory.LvT.LocF.incf_fin_dn [Finite F] (p : PP Lc n) : {p₀ : PP Lc n | p₀.Inc p}.Finite := by sorry
