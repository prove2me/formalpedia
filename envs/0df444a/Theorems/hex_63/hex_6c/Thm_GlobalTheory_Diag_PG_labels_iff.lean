-- Prove2me | Theorems.hex_63.hex_6c.Thm_GlobalTheory_Diag_PG_labels_iff
-- name    : GlobalTheory.Diag.PG.labels_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:29:51.993814+00:00
-- url     : https://prove2.me/theorems/636cac72-3148-4228-ab09-848f761c2aaa
-- title:
--   PG: labels iff
-- statement:
--   The PG construction uses the labels iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SecondLabelsNonempty.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SecondLabelsNonempty.lean#L99-L100

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG
open Formalism.BasicNotions
variable (D : D7)

theorem GlobalTheory.Diag.PG.labels_iff (x eps CG : ℝ) : Labels D x eps CG ↔ DeadLabels D.host ∧ LiveLabels D x eps CG := by sorry
