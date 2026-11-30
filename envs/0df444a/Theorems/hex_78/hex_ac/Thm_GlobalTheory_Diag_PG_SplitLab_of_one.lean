-- Prove2me | Theorems.hex_78.hex_ac.Thm_GlobalTheory_Diag_PG_SplitLab_of_one
-- name    : GlobalTheory.Diag.PG.SplitLab.of_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:48:19.887813+00:00
-- url     : https://prove2.me/theorems/78ac28b8-3496-4d45-bd47-1ee113587f13
-- title:
--   Split Lab: of one
-- statement:
--   The Split Lab construction uses the of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SecondLabelsNonempty.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SecondLabelsNonempty.lean#L77-L79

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

theorem GlobalTheory.Diag.PG.SplitLab.of_one {R : Ranks} {H : Host R} {x eps : ℝ} (h : ⌊x ^ (eps / 5)⌋₊ ≤ H.splitBound)
    (ho : (R.o : ℝ) ≤ x ^ (eps / 100)) (hQ : (H.QS : ℝ) ≤ 4 * R.n * x ^ (eps / 100)) : SplitLab H x eps := by sorry
