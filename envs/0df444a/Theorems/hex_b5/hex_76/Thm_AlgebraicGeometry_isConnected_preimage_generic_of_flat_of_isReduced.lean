-- Prove2me | Theorems.hex_b5.hex_76.Thm_AlgebraicGeometry_isConnected_preimage_generic_of_flat_of_isReduced
-- name    : AlgebraicGeometry.isConnected_preimage_generic_of_flat_of_isReduced
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:04:56.040292+00:00
-- url     : https://prove2.me/theorems/b576c019-45f1-50cc-96fd-4eb508d5afcd
-- title:
--   Connected generic fibre from a reduced special fibre over a discrete valuation ring
-- statement:
--   Let $R$ be a discrete valuation ring with uniformizer $\varpi$, $f:X\to\operatorname{Spec}R$ flat with $X$ connected, and suppose $\Gamma(U,\mathcal O_X)/\varpi$ is reduced for every affine open $U$ (reduced special fibre). Then the generic fibre is connected.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 28.7 (tag 055J), p. 85. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.isConnected_preimage_generic_of_flat_of_isReduced
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : Irreducible ϖ)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Flat f] [ConnectedSpace X]
    (hred : ∀ U : X.Opens, IsAffineOpen U →
      _root_.IsReduced (Γ(X, U) ⧸ Ideal.span {X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ))})) :
    _root_.IsConnected (f ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)}) := by sorry
