-- Prove2me | Theorems.hex_a3.hex_66.Thm_WeilConjectures_TraceFormula_ModEll_PNCd_VanGood_of_bounded
-- name    : WeilConjectures.TraceFormula.ModEll.PNCd.VanGood.of_bounded
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T23:12:22.265886+00:00
-- url     : https://prove2.me/theorems/a36622d7-8366-55fc-9ef7-96a33fd9d810
-- title:
--   The vanishing property holds for bounded complexes when it holds for their cohomology objects
-- statement:
--   Let $\mathcal A$ be abelian with a derived category, $V$ an object of $D(\mathcal A)$, $D\in\mathbb Z$ and $P$ an isomorphism-invariant property of pairs (degree, object) such that $P(n,A)$ implies `VanGood V D` $(A[-n])$. Then for every $d\in\mathbb N$ and every $X$ concentrated in degrees $[a,a+d]$ whose cohomology objects $H^i(X)$ satisfy $P(i,\cdot)$ for $a\le i\le a+d$, `VanGood V D X` holds.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_80.hex_88.Def_WeilConjectures_TraceFormula_CorollaryPNCdLeray

open WeilConjectures WeilConjectures.TraceFormula WeilConjectures.TraceFormula.ModEll
open WeilConjectures.TraceFormula.ModEll.PNCd
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Pretriangulated AlgebraicGeometry Opposite FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.ModEll
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]
  (V : DerivedCategory 𝒜) (D : ℤ) (P : ℤ → 𝒜 → Prop)

theorem WeilConjectures.TraceFormula.ModEll.PNCd.VanGood.of_bounded (hPi : ∀ {A B : 𝒜} (n : ℤ), (A ≅ B) → P n A → P n B)
    (hP : ∀ (A : 𝒜) (n : ℤ), P n A → VanGood V D ((singleFunctor 𝒜 n).obj A)) :
    ∀ (d : ℕ) (X : DerivedCategory 𝒜) (a : ℤ), X.IsGE a → X.IsLE (a + d) →
      (∀ i, a ≤ i → i ≤ a + d → P i ((homologyFunctor 𝒜 i).obj X)) → VanGood V D X := by sorry
