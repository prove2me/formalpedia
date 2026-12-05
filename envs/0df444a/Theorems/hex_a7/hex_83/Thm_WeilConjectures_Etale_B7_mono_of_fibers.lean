-- Prove2me | Theorems.hex_a7.hex_83.Thm_WeilConjectures_Etale_B7_mono_of_fibers
-- name    : WeilConjectures.Etale.B7.mono_of_fibers
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:42.372579+00:00
-- url     : https://prove2.me/theorems/a7831bd6-2add-5e28-9e2c-55af22040828
-- title:
--   Monomorphisms of étale sheaves are detected on geometric stalks
-- statement:
--   Let $Y$ be a scheme (universe $u$) and $f:G\to H$ a morphism of abelian sheaves on $Y_{ét}$. If the stalk of $f$ at every geometric point $\operatorname{Spec}\Omega\to Y$, $\Omega$ algebraically closed, is a monomorphism, then $f$ is a monomorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 29.10 (tag 03PU): a map of étale sheaves is injective, surjective or an isomorphism iff it is so on all stalks at geometric points; a complex is exact iff it is exact on stalks, p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)
variable {Y : Scheme.{u}}

theorem WeilConjectures.Etale.B7.mono_of_fibers {G H : SmallEtaleAbelianSheaf Y} (f : G ⟶ H)
    (key : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y),
      Mono ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{u + 1}).map f)) : Mono f := by sorry
