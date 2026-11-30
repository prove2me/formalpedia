-- Prove2me | Theorems.hex_80.hex_6f.Thm_GlobalTheory_RealTranslCob_single_inr_mem_stdLat
-- name    : GlobalTheory.RealTranslCob.single_inr_mem_stdLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:25.142817+00:00
-- url     : https://prove2.me/theorems/806f66b0-3faf-4c50-9882-0201a2261558
-- title:
--   Real Transl Cob: single inr mem std Lat
-- statement:
--   The Real Transl Cob construction uses the single inr mem std Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveCocycleLocalTrivial.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveCocycleLocalTrivial.lean#L18-L21

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Definitions.hex_bf.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleLocalTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.RealTranslCob

theorem GlobalTheory.RealTranslCob.single_inr_mem_stdLat {g : ℕ} (i : Fin g) :
    Pi.single (Sum.inr i) (1 : ℝ) ∈ stdLat g := by sorry
