-- Prove2me | Theorems.hex_51.hex_44.Thm_WeilConjectures_PoincareDuality_TraceFK_lineKummer_KummerClass_common_fibre
-- name    : WeilConjectures.PoincareDuality.TraceFK.lineKummer_KummerClass_common_fibre
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:17.045791+00:00
-- url     : https://prove2.me/theorems/5144b425-cff4-5759-8659-76b6adc3edbf
-- title:
--   Kummer classes of the projective line agree on a common fibre
-- statement:
--   Here `projectiveLineKummerMap` is the map $\mathbb Z/m\to R^2\pi_*\mu_m$ on $\mathbb P^1_A$ given by the Kummer class of $\mathcal O(1)$, for $m$ invertible and a primitive $m$-th root of unity $\zeta$ in $A$. Along $A\to B\to\Omega$, the Kummer classes of $\mathbb P^1_A$ and $\mathbb P^1_B$ restrict to the same class on $\mathbb P^1_\Omega$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_e1.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineClass

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve

theorem WeilConjectures.PoincareDuality.TraceFK.lineKummer_KummerClass_common_fibre
    {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω] [IsAlgClosed Ω]
    (φ : A →+* B) (ρ : B →+* Ω)
    {g : P1 B ⟶ P1 A} {w : P1 Ω ⟶ P1 B}
    (h : IsPullback g (P1.π B) (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hw : IsPullback w (P1.π Ω) (P1.π B) (Spec.map (CommRingCat.ofHom ρ)))
    (m : ℕ) [NeZero m] {ζA : A} {ζB : B}
    (hζA : ζA ^ m = 1) (huA : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζA ^ k - 1))
    (hζB : ζB ^ m = 1) (huB : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζB ^ k - 1))
    (hroot : φ ζA = ζB)
    (hΓA : IsUnit (m : Γ(P1 A, ⊤))) (hΓB : IsUnit (m : Γ(P1 B, ⊤)))
    (hmΩ : (m : Ω) ≠ 0) :
    res w (constZN (P1 B) m) 2
      ((res g (constZN (P1 A) m) 2 (projectiveLineKummerClass A m hζA huA hΓA)).comp
        (Ext.mk₀ (constIso g (ZN.{0} m)).hom) (add_zero 2)) =
      res w (constZN (P1 B) m) 2 (projectiveLineKummerClass B m hζB huB hΓB) := by sorry
