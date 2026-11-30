-- Prove2me | Theorems.hex_75.hex_d8.Thm_GlobalTheory_SplittingAlgebra_adjoin_perm_eq_top
-- name    : GlobalTheory.SplittingAlgebra.adjoin_perm_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:39.813804+00:00
-- url     : https://prove2.me/theorems/75d85e21-b5bc-46d2-81f9-617920d2d0c8
-- title:
--   Splitting Algebra: adjoin perm eq top
-- statement:
--   The Splitting Algebra construction uses the adjoin perm eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialsSpan.lean#L77-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialsSpan.lean#L77-L107

import Mathlib
import Definitions.hex_0e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialsSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Polynomial
open GlobalTheory GlobalTheory.SplittingAlgebra

theorem GlobalTheory.SplittingAlgebra.adjoin_perm_eq_top {K : Type} [Field K] {t : ℕ} (α : Fin t → K)
    (hα : Function.Injective α) (f : Equiv.Perm (Fin t) → K) :
    f ∈ Algebra.adjoin K (Set.range fun (c : Fin t) (σ : Equiv.Perm (Fin t)) => α (σ c)) := by sorry
