-- Prove2me | Theorems.hex_80.hex_35.Thm_WeilConjectures_PoincareDuality_TraceFK_lineKummer_projectiveKummer_baseChange
-- name    : WeilConjectures.PoincareDuality.TraceFK.lineKummer_projectiveKummer_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:25.958139+00:00
-- url     : https://prove2.me/theorems/8035561f-2639-5c75-b24a-fe23b6e1a279
-- title:
--   The Kummer class of the projective line commutes with base change
-- statement:
--   Here `projectiveLineKummerMap` is the map $\mathbb Z/m\to R^2\pi_*\mu_m$ on $\mathbb P^1_A$ given by the Kummer class of $\mathcal O(1)$, for $m$ invertible and a primitive $m$-th root of unity $\zeta$ in $A$. For $A\to B$ of finite type over a perfect field with compatible roots of unity, the Kummer class of $\mathbb P^1_B$ is the restriction of that of $\mathbb P^1_A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite GrothendieckTopology
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve

theorem WeilConjectures.PoincareDuality.TraceFK.lineKummer_projectiveKummer_baseChange
    (K : Type) [Field K] [PerfectField K]
    {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra.FiniteType K A] [Algebra K B] [Algebra.FiniteType K B]
    (φ : A →+* B) {g : P1 B ⟶ P1 A}
    (h : IsPullback g (P1.π B) (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (m : ℕ) [NeZero m] {ζA : A} {ζB : B}
    (hζA : ζA ^ m = 1) (huA : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζA ^ k - 1))
    (hζB : ζB ^ m = 1) (huB : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζB ^ k - 1))
    (hroot : φ ζA = ζB)
    (hΓA : IsUnit (m : Γ(P1 A, ⊤))) (hΓB : IsUnit (m : Γ(P1 B, ⊤)))
    (hmB : IsUnit (m : B)) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        (projectiveLineKummerMap A m hζA huA hΓA) ≫
      higherDirectImageBaseChange h 2 (constZN (P1 A) m) ≫
      (higherDirectImage (P1.π B) 2).map (constIso g (ZN.{0} m)).hom =
    (constIso (Spec.map (CommRingCat.ofHom φ)) (ZN.{0} m)).hom ≫
      projectiveLineKummerMap B m hζB huB hΓB := by sorry
