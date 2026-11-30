-- Prove2me | Theorems.hex_a6.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Top_partialSum_sub_mean_bounds
-- name    : GlobalTheory.CompanionTheory.Ar.Top.partialSum_sub_mean_bounds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:16:57.029473+00:00
-- url     : https://prove2.me/theorems/a637580c-62d6-5235-8dbe-ab41d5cae844
-- title:
--   Top: partial Sum sub mean bounds
-- statement:
--   The Top construction uses the partial Sum sub mean bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/DominantPartialSumBounds.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/DominantPartialSumBounds.lean#L9-L10

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_85.hex_a5.Def_Development_WeilBound_CoreStatements_FlagImmersions_PartialSumOrderedBounds
import Definitions.hex_b6.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DominantPartialSumBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.partialSum_sub_mean_bounds : ∀ (N j : ℕ) (u : Fin N → ℝ), j ≤ N → 0 < N → (∀ a b : Fin N, a ≤ b → u b ≤ u a) → 0 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), u i) - j * ((∑ i, u i) / N) ∧ (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), u i) - j * ((∑ i, u i) / N) ≤ ∑ i, |u i| ∧ |∑ i, u i| ≤ ∑ i, |u i| := by sorry
