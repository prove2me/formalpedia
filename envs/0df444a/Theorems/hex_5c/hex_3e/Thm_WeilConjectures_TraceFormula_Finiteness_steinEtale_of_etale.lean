-- Prove2me | Theorems.hex_5c.hex_3e.Thm_WeilConjectures_TraceFormula_Finiteness_steinEtale_of_etale
-- name    : WeilConjectures.TraceFormula.Finiteness.steinEtale_of_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:32.983804+00:00
-- url     : https://prove2.me/theorems/5c3eb01e-8213-5547-8115-01db208842c9
-- title:
--   Stein factorization of a proper smooth scheme with étale global sections
-- statement:
--   Let $R$ be a noetherian integrally closed domain and $h:X\to\operatorname{Spec}R$ proper and smooth with $X$ integral and $\Gamma(X,\mathcal O_X)$ étale over $R$. Then there are a finite étale $R$-algebra $R''$ and $h'':X\to\operatorname{Spec}R''$ over $R$ that is geometrically connected.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.TraceFormula.Finiteness.steinEtale_of_etale (R : Type) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsNoetherianRing R] {X : Scheme.{0}} (h : X ⟶ Spec (.of R))
    [IsProper h] [Smooth h] [IsIntegral X]
    (hΓ : letI := ((Scheme.ΓSpecIso (.of R)).inv ≫ h.appTop).hom.toAlgebra
      Algebra.Etale R Γ(X, ⊤)) :
    ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R R''), Module.Finite R R'' ∧
      Algebra.Etale R R'' ∧ ∃ h'' : X ⟶ Spec (.of R''),
        h'' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'')) = h ∧ GeometricallyConnected h'' := by sorry
