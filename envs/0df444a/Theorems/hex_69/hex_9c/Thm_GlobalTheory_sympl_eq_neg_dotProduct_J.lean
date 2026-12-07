-- Prove2me | Theorems.hex_69.hex_9c.Thm_GlobalTheory_sympl_eq_neg_dotProduct_J
-- name    : GlobalTheory.sympl_eq_neg_dotProduct_J
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:24:20.98757+00:00
-- url     : https://prove2.me/theorems/699ca606-990b-5212-b211-bdf779e59469
-- title:
--   Global Theory: sympl eq neg dot Product J
-- statement:
--   The Global Theory construction uses the sympl eq neg dot Product J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticGroupMatrixOfPreservesPhaseSpace.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticGroupMatrixOfPreservesPhaseSpace.lean#L10-L14

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_1b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticGroupMatrixOfPreservesPhaseSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap Matrix
open GlobalTheory
open Matrix

theorem GlobalTheory.sympl_eq_neg_dotProduct_J {l : Type} [Fintype l] [DecidableEq l] (w w' : l ⊕ l → ℝ) :
    GlobalTheory.RealWeil.sympl w w' = -(w ⬝ᵥ (J l ℝ *ᵥ w')) := by sorry
