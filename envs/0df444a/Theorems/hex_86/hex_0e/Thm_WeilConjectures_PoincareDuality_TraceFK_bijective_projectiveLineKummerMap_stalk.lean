-- Prove2me | Theorems.hex_86.hex_0e.Thm_WeilConjectures_PoincareDuality_TraceFK_bijective_projectiveLineKummerMap_stalk
-- name    : WeilConjectures.PoincareDuality.TraceFK.bijective_projectiveLineKummerMap_stalk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:16.701194+00:00
-- url     : https://prove2.me/theorems/860ec524-c32a-5b17-9c62-c289fd1eb314
-- title:
--   The Kummer map of the projective line on stalks
-- statement:
--   Here `projectiveLineKummerMap` is the map $\mathbb Z/m\to R^2\pi_*\mu_m$ on $\mathbb P^1_A$ given by the Kummer class of $\mathcal O(1)$, for $m$ invertible and a primitive $m$-th root of unity $\zeta$ in $A$. At every geometric point $\rho:A\to\Omega$ with $\Omega$ algebraically closed, the Kummer map is bijective on stalks.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve
open GrothendieckTopology
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.bijective_projectiveLineKummerMap_stalk
    (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (ρ : A →+* Ω) {v : P1 Ω ⟶ P1 A}
    (h : IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) (hmA : IsUnit (m : A)) :
    Function.Bijective ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom ρ))).sheafFiber.map
      (projectiveLineKummerMap A m hζ hu hm)) := by sorry
