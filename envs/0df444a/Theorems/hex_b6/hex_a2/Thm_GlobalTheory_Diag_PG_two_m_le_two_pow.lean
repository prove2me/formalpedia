-- Prove2me | Theorems.hex_b6.hex_a2.Thm_GlobalTheory_Diag_PG_two_m_le_two_pow
-- name    : GlobalTheory.Diag.PG.two_m_le_two_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:52:38.191743+00:00
-- url     : https://prove2.me/theorems/b6a250e3-45c0-4c2e-a052-c951638fd720
-- title:
--   PG: two m le two pow
-- statement:
--   The PG construction uses the two m le two pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SecondLabelsNonempty.lean#L167-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SecondLabelsNonempty.lean#L167-L181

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

theorem GlobalTheory.Diag.PG.two_m_le_two_pow {R : Ranks} (H : Host R) (h : (R.m : ℝ) ^ 4 ≤ R.f) : 2 * R.m ≤ 2 ^ R.e := by sorry
