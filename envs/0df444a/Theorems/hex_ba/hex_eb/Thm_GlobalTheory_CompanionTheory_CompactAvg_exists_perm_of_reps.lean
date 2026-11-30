-- Prove2me | Theorems.hex_ba.hex_eb.Thm_GlobalTheory_CompanionTheory_CompactAvg_exists_perm_of_reps
-- name    : GlobalTheory.CompanionTheory.CompactAvg.exists_perm_of_reps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:43:42.780526+00:00
-- url     : https://prove2.me/theorems/baeba56b-4b89-5cfe-997f-bbae1b77cec2
-- title:
--   Compact Avg: exists perm of reps
-- statement:
--   The Compact Avg construction uses the exists perm of reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactFixedVectorProjection.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactFixedVectorProjection.lean#L9-L25

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_3e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFixedVectorProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompactAvg

theorem GlobalTheory.CompanionTheory.CompactAvg.exists_perm_of_reps {G : Type} [Group G] (J H : Subgroup G) {r : ℕ} (x : Fin r → G)
    (hx : ∀ i, x i ∈ J) (hu : ∀ y ∈ J, ∃! i, (x i)⁻¹ * y ∈ H) {j : G} (hj : j ∈ J) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, (x (σ i))⁻¹ * (j * x i) ∈ H := by sorry
