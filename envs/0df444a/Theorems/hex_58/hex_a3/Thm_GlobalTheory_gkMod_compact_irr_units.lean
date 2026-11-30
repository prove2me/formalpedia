-- Prove2me | Theorems.hex_58.hex_a3.Thm_GlobalTheory_gkMod_compact_irr_units
-- name    : GlobalTheory.gkMod_compact_irr_units
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:34:32.72186+00:00
-- url     : https://prove2.me/theorems/58a3792c-df5d-5ae7-857b-a52768e911f7
-- title:
--   Global Theory: gk Mod compact irr units
-- statement:
--   The Global Theory construction uses the gk Mod compact irr units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntertwinerMapHighestWeightVectorCompact.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntertwinerMapHighestWeightVectorCompact.lean#L32-L39

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_8d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLinearEquivOfIrreducibleIsHW
import Definitions.hex_01.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntertwinerMapHighestWeightVectorCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH
open GlobalTheory

theorem GlobalTheory.gkMod_compact_irr_units {n : ℕ} (M : GKMod n 0) (h : Formalism.MainNotions.SchurIrreducible.IrrGK M)
    (S : Submodule ℂ M.V)
    (hS : ∀ a b : Fin n, ∀ x ∈ S, M.act (Eab (Sum.inl a : Ix n 0) (Sum.inl b)) x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by sorry
