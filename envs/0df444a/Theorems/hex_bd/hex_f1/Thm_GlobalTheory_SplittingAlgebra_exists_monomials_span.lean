-- Prove2me | Theorems.hex_bd.hex_f1.Thm_GlobalTheory_SplittingAlgebra_exists_monomials_span
-- name    : GlobalTheory.SplittingAlgebra.exists_monomials_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:18.136281+00:00
-- url     : https://prove2.me/theorems/bdf130bf-5805-5ca4-988b-84e452da33e5
-- title:
--   Splitting Algebra: exists monomials span
-- statement:
--   The Splitting Algebra construction uses the exists monomials span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialsSpan.lean#L8-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialsSpan.lean#L8-L75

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

theorem GlobalTheory.SplittingAlgebra.exists_monomials_span (t : ℕ) : ∃ e : Fin t.factorial → Fin t → ℕ,
    ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (y : Fin t → A),
      (∏ c, (X - C (y c))) ∈ Polynomial.lifts (algebraMap R A) →
      ∀ a ∈ Algebra.adjoin R (Set.range y),
        ∃ cf : Fin t.factorial → R, a = ∑ k, cf k • ∏ c, y c ^ e k c := by sorry
