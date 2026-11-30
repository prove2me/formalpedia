-- Prove2me | Theorems.hex_c3.hex_50.Thm_GlobalTheory_CompanionTheory_TopGroup_homeomorph_prod_of_closed_complements
-- name    : GlobalTheory.CompanionTheory.TopGroup.homeomorph_prod_of_closed_complements
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:02.208423+00:00
-- url     : https://prove2.me/theorems/c3506f34-02bf-4d60-aaef-9d0690d53da4
-- title:
--   Top Group: homeomorph prod of closed complements
-- statement:
--   The Top Group construction uses the homeomorph prod of closed complements property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemidirectProductHomeomorphOfClosedComplement.lean#L7-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemidirectProductHomeomorphOfClosedComplement.lean#L7-L74

import Mathlib
import Definitions.hex_56.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemidirectProductHomeomorphOfClosedComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TopGroup

theorem GlobalTheory.CompanionTheory.TopGroup.homeomorph_prod_of_closed_complements :
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
      [T2Space Q] [SecondCountableTopology Q] (N M : Subgroup Q),
      IsClosed (N : Set Q) → IsClosed (M : Set Q) → (∀ q, ∃ n ∈ N, ∃ m ∈ M, q = n * m) →
      (∀ x, x ∈ N → x ∈ M → x = 1) →
      ∃ Φ : (N × M) ≃ₜ Q, ∀ p, Φ p = (p.1 : Q) * (p.2 : Q) := by sorry
