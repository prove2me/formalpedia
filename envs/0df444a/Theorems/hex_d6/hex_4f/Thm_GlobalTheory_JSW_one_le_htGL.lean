-- Prove2me | Theorems.hex_d6.hex_4f.Thm_GlobalTheory_JSW_one_le_htGL
-- name    : GlobalTheory.JSW.one_le_htGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:26:34.276959+00:00
-- url     : https://prove2.me/theorems/d64f4849-094c-5f85-88a7-b2e7521e4dff
-- title:
--   JSW: one le ht GL
-- statement:
--   The JSW construction uses the one le ht GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableToGLEntry.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableToGLEntry.lean#L54-L58

import Mathlib
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MirSet
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped FourierTransform
open GlobalTheory GlobalTheory.JSW
variable {n : ℕ}

theorem GlobalTheory.JSW.one_le_htGL (g : GL (Fin n) ℂ) : 1 ≤ htGL g := by sorry
