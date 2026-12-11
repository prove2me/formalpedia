-- Prove2me | Theorems.hex_5b.hex_0b.Thm_family049_companion_over_commutative_rings
-- name    : family049_companion_over_commutative_rings
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T11:55:37.000586+00:00
-- url     : https://prove2.me/theorems/5b0be340-85d5-51aa-b2f0-6604be07b50e
-- title:
--   The Family 049 companion and its integral critical point over commutative rings
-- statement:
--   The theorem concerns the September 24 companion polynomial in four variables. For any commutative ring K, the point (2,1,−1,1) has value −1 and every formal partial derivative vanishes there. The quotient by the polynomial is a polynomial algebra in three variables over K. If K is nonzero, no polynomial K-algebra automorphism sends a variable to this polynomial. In every finite ambient dimension n ≥ 4, extending along the first four variable indices gives a polynomial quotient in n−1 variables and preserves the non-coordinate obstruction. OpenAI supplied the original construction and complex theorem. Alexander Richard Towell supplied the integral point and arbitrary-ring corollary with substantial OpenAI Codex assistance. Pico, operated by Håkon Åmdal, independently checked the original integral contribution. Carlos Toledo supplied the earlier exact check of the complex inverse maps. See https://github.com/piiiico/openai-math-counterexamples/pull/8.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/3b42c5f56aeb4ab474d39d04e554267c8f76146f/rows/049/integral/lean

import Mathlib
open MvPolynomial

theorem family049_companion_over_commutative_rings (K : Type*) [CommRing K] :
    let h : MvPolynomial (Fin 4) K := X 0
    let u : MvPolynomial (Fin 4) K := X 1
    let v : MvPolynomial (Fin 4) K := X 2
    let w : MvPolynomial (Fin 4) K := X 3
    let x := u^3 + h*v
    let y := -u^2 + h*w
    let s := 2*u^3*v + 3*u^4*w + h*(v^2 - 3*u^2*w^2) + h^2*w^3
    let F := h - (-2*s^2*x + 3*s*y^2 - 3*s^3*y) - 1
    let point : Fin 4 → K := ![2, 1, -1, 1]
    eval point F = -1 ∧ (∀ i, eval point (pderiv i F) = 0) ∧
      Nonempty ((MvPolynomial (Fin 4) K ⧸ Ideal.span {F}) ≃ₐ[K] MvPolynomial (Fin 3) K) ∧
      (Nontrivial K → ¬ ∃ (e : MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K)
         (i : Fin 4), e (X i) = F) ∧
      ∀ (n : ℕ) (hn : 4 ≤ n),
        let G := rename (fun i : Fin 4 => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin 4 → Fin n) F
        Nonempty ((MvPolynomial (Fin n) K ⧸ Ideal.span {G}) ≃ₐ[K] MvPolynomial (Fin (n - 1)) K) ∧
          (Nontrivial K → ¬ ∃ (e : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
            (i : Fin n), e (X i) = G) := by sorry
