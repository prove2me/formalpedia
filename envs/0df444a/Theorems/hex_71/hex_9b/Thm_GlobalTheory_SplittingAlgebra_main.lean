-- Prove2me | Theorems.hex_71.hex_9b.Thm_GlobalTheory_SplittingAlgebra_main
-- name    : GlobalTheory.SplittingAlgebra.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:08:05.768557+00:00
-- url     : https://prove2.me/theorems/719bdf97-387a-49d2-b4d5-2820f0f1a22c
-- title:
--   Splitting Algebra: main
-- statement:
--   The Splitting Algebra construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialsSpan.lean#L115-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialsSpan.lean#L115-L173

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

theorem GlobalTheory.SplittingAlgebra.main : ∀ {O X : Type} [CommRing O] [IsDomain O] [Finite X] (T : Subalgebra O (X → O)) (t : ℕ) (α : X → Fin t → O), (∀ x, Function.Injective (α x)) → (∀ x y, x ≠ y → ∃ f ∈ T, f x ≠ f y) → (∀ j, (fun x => (∏ c, (Polynomial.X - Polynomial.C (α x c))).coeff j) ∈ T) → let T' : Subalgebra O (X × Equiv.Perm (Fin t) → O) := Algebra.adjoin O ((fun f : X → O => fun x' => f x'.1) '' (T : Set (X → O)) ∪ Set.range fun c : Fin t => fun x' => α x'.1 (x'.2 c)); ∃ b : Fin t.factorial → X × Equiv.Perm (Fin t) → O, (∀ k, b k ∈ T') ∧ ∀ f ∈ T', ∃! cf : Fin t.factorial → T, f = ∑ k, (fun x' => (cf k : X → O) x'.1) * b k := by sorry
