-- Prove2me | Theorems.hex_67.hex_4d.Thm_WeilConjectures_TraceFormula_ModEll_FinGood_of_bounded
-- name    : WeilConjectures.TraceFormula.ModEll.FinGood.of_bounded
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:51:46.527899+00:00
-- url     : https://prove2.me/theorems/674d8d96-1be3-55c0-902a-4a041d2a5af3
-- title:
--   A property of bounded complexes in the derived category deduced from their cohomology objects
-- statement:
--   Let $\mathcal A$ be an abelian category, $V$ an object of its derived category and $P$ an isomorphism-invariant property of objects of $\mathcal A$ such that every shifted single complex $A[-n]$ with $P(A)$ satisfies `FinGood V`. Then every complex $X$ concentrated in degrees $[a,a+d]$ whose cohomology objects in that range satisfy $P$ satisfies `FinGood V` (induction on $d$ through truncation triangles).
-- source:
--   Auxiliary lemma of this formalization (derived categories, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_89.hex_a8.Def_WeilConjectures_TraceFormula_CorollaryModEllFinGood

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.ModEll
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory
variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]
  (V : DerivedCategory 𝒜) (P : 𝒜 → Prop)

theorem WeilConjectures.TraceFormula.ModEll.FinGood.of_bounded (hPi : ∀ {A B : 𝒜}, (A ≅ B) → P A → P B)
    (hP : ∀ (A : 𝒜) (n : ℤ), P A → FinGood V ((singleFunctor 𝒜 n).obj A)) :
    ∀ (d : ℕ) (X : DerivedCategory 𝒜) (a : ℤ), X.IsGE a → X.IsLE (a + d) →
      (∀ i, a ≤ i → i ≤ a + d → P ((homologyFunctor 𝒜 i).obj X)) → FinGood V X := by sorry
