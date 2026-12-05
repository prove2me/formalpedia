-- Prove2me | Theorems.hex_a0.hex_ed.Thm_WeilConjectures_Etale_bijective_pullbackH_of_universalHomeo
-- name    : WeilConjectures.Etale.bijective_pullbackH_of_universalHomeo
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:51.153582+00:00
-- url     : https://prove2.me/theorems/a0edd70f-9898-59de-936d-a66b58a389fb
-- title:
--   Étale cohomology is invariant under universal homeomorphisms
-- statement:
--   Let $f:Y\to X$ be integral, universally injective and surjective. Then $f^*:H^q(X,\Lambda)\to H^q(Y,\Lambda)$ (Lean `pullbackH`) is bijective for constant $\Lambda$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 45.4 (tag 03SI), topological invariance of étale cohomology, p. 67. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Proposition 3.12 and Corollary 3.13, p. 34 (PDF p. 50). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.bijective_pullbackH_of_universalHomeo {X Y : Scheme.{0}} (f : Y ⟶ X)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f] (Λ : Ab.{1}) (q : ℕ) :
    Function.Bijective (pullbackH f Λ q) := by sorry
