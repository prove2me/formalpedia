-- Prove2me | Theorems.hex_b6.hex_14.Thm_WeilConjectures_Etale_CurveCd_subsingleton_H_of_proper_smooth_dimLeOne
-- name    : WeilConjectures.Etale.CurveCd.subsingleton_H_of_proper_smooth_dimLeOne
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:43.794386+00:00
-- url     : https://prove2.me/theorems/b61425d5-7e8f-5425-b747-6618a0b484bf
-- title:
--   Cohomological dimension two of a proper smooth curve for constructible torsion coefficients
-- statement:
--   Let $K$ be algebraically closed and $c_X:X\to\operatorname{Spec}K$ proper and smooth with $\dim X\le 1$. Let $\ell$ be invertible in $K$ and $G$ a constructible torsion abelian sheaf on $X_{ét}$ killed by $\ell$. Then $H^r(X_{ét},G)=0$ for all $r>2$.
--
--   **Formalization Note.** The statement sits in a section with an unused proper morphism $c:Z\to\operatorname{Spec}K$; it plays no role.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.11 (tag 03RT): torsion cohomology of a finite type scheme of dimension 1 over an algebraically closed field vanishes in degrees ≥ 3, p. 156. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]
variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

theorem WeilConjectures.Etale.CurveCd.subsingleton_H_of_proper_smooth_dimLeOne {X : Scheme.{0}} (cX : X ⟶ Spec (.of K))
    [IsProper cX] [Smooth cX] (hdim : topologicalKrullDim X ≤ 1) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0)
    (G : SmallEtaleAbelianSheaf X) (hG : IsConstructibleTorsion G) (hℓG : ℓ • 𝟙 G = 0) (r : ℕ)
    (hr : 2 < r) : Subsingleton (G.H r) := by sorry
