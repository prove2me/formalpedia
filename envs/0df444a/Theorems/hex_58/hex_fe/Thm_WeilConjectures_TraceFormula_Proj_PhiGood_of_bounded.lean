-- Prove2me | Theorems.hex_58.hex_fe.Thm_WeilConjectures_TraceFormula_Proj_PhiGood_of_bounded
-- name    : WeilConjectures.TraceFormula.Proj.PhiGood.of_bounded
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:01:03.991744+00:00
-- url     : https://prove2.me/theorems/58fefeb8-c28b-5844-a3be-bc07b980f8a8
-- title:
--   A good property on bounded complexes
-- statement:
--   Let $P$ be a property of objects of $\mathcal A$ stable under isomorphism such that every $A[n]$ with $P(A)$ is $\Phi$-good. Then every complex concentrated in degrees $[a,a+d]$ whose cohomology objects satisfy $P$ is $\Phi$-good.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fe.hex_d2.Def_WeilConjectures_TraceFormula_TriangulatedHomBijectivity

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory
variable {𝒜 𝒟 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] [Category* 𝒟]
  [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒟] (Φ : DerivedCategory 𝒜 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]
  (V : DerivedCategory 𝒜) (P : 𝒜 → Prop)

theorem WeilConjectures.TraceFormula.Proj.PhiGood.of_bounded (hPi : ∀ {A B : 𝒜}, (A ≅ B) → P A → P B)
    (hP : ∀ (A : 𝒜) (n : ℤ), P A → ΦGood Φ V ((singleFunctor 𝒜 n).obj A)) :
    ∀ (d : ℕ) (X : DerivedCategory 𝒜) (a : ℤ), X.IsGE a → X.IsLE (a + d) →
      (∀ i, a ≤ i → i ≤ a + d → P ((homologyFunctor 𝒜 i).obj X)) → ΦGood Φ V X := by sorry
