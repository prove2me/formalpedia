-- Prove2me | Theorems.hex_85.hex_8f.Thm_AdiabaticQPE_theorem_3
-- name    : AdiabaticQPE.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:13.928821+00:00
-- url     : https://prove2.me/theorems/858ff774-2942-5720-a980-7e20aa13bc5a
-- title:
--   Theorem 3 — weighted global superadiabatic estimate
-- statement:
--   Fix $q>1$ and constants $C_0,R_0>0$. There are $C,c>0$, depending only on $C_0,R_0,q$, with the following property. Let $Z>0$ and let $K:[0,Z]\to\mathbb C^{2\times2}$ be smooth and self-adjoint with two simple eigenvalues separated by a gap at least $2$; let $P(z)$ be its instantaneous ground-state projector. Assume
--   $$
--   K^{(n)}(0)=K^{(n)}(Z)=0\quad(n\ge1)\qquad(33),
--   $$
--   $$
--   \|K^{(n)}\|_\infty\le C_0R_0^{\,n}M_n,\qquad\|K^{(n)}\|_1\le C_0R_0^{\,n}M_n\quad(n\ge1)\qquad(34).
--   $$
--   If $U_A$ solves $i\,\frac{d}{dz}U_A(z)=AK(z)U_A(z)$, $U_A(0)=I$ (35), then for all $A\ge1$,
--   $$
--   \|(I-P(Z))\,U_A(Z)\,P(0)\|\le C\exp\!\Big(-c\,\frac{A}{[\log(e+A)]^q}\Big)\qquad(36).
--   $$
--
--   The constants do not depend on the length $Z$ of the interval; this is the superadiabatic input of Theorem 1, applied to the normalized comparator whose interval length is of order $\nu^{-1}$.
--
--   **Formalization Note** The gap condition is $r(z)\ge1$, where the eigenvalues of $K(z)$ are $t(z)\pm r(z)$; $P$ is the projector onto the eigenspace of $t-r$. Derivatives are entrywise and within $[0,Z]$ (one-sided at the ends), norms spectral, and $U_A$ is any solution of (35).
--
--   Differences from the source:
--   - reading: constants 'depending only on $C_0,R_0,q$' → $\exists C,c>0$ chosen after $q,C_0,R_0$ and before $Z$, $K$, $A$; reason: the stated dependence; independence of $Z$ is the theorem's purpose (p. 9)
--   - encoding: two simple eigenvalues separated by a gap at least $2$ → $K(z)$ Hermitian with half-gap $\sqrt{|(K_{00}-K_{11})/2|^2+|K_{01}|^2}\ge1$; reason: for a Hermitian $2\times2$ matrix the eigenvalues are $t\pm r$ with this $r$
--   - encoding: constants $C_0,R_0$; interval $[0,Z]$ → $C_0,R_0>0$, $Z>0$; reason: bounds (34) with nonpositive constants only hold for constant $K$, which is covered by any positive constants
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Theorem 3, p. 9

import Mathlib
import Definitions.hex_3a.hex_14.Def_AdiabaticQPE_Basic

namespace AdiabaticQPE

/-- **Theorem 3 (Weighted global superadiabatic estimate)**, arXiv:2605.22770v1, p. 9,
Eqs. (33)–(36). Let `K : [0, Z] → ℂ^{2×2}` be smooth and Hermitian with two simple eigenvalues
separated by a gap at least `2`, `P(z)` its ground-state projector. Assume
`K^{(n)}(0) = K^{(n)}(Z) = 0` (`n ≥ 1`) (33) and `‖K^{(n)}‖_∞ ≤ C₀ R₀^n M_n`,
`‖K^{(n)}‖₁ ≤ C₀ R₀^n M_n` (`n ≥ 1`) (34). Let `U_A` solve `i U_A' = A K U_A`, `U_A(0) = I` (35).
Then there are `C, c > 0` depending only on `C₀, R₀, q` (not on `Z`) such that for all `A ≥ 1`,
`‖(I − P(Z)) U_A(Z) P(0)‖ ≤ C exp(−c A / [log(e + A)]^q)` (36). -/
theorem theorem_3 (q : ℝ) (hq : 1 < q) (C₀ R₀ : ℝ) (hC₀ : 0 < C₀) (hR₀ : 0 < R₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ Z : ℝ, 0 < Z → ∀ K : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      MatContDiffOn K (Set.Icc 0 Z) →
      (∀ z ∈ Set.Icc (0 : ℝ) Z, (K z).IsHermitian ∧ 1 ≤ halfGap2 (K z)) →
      (∀ n : ℕ, 1 ≤ n →
        matIterDerivWithin n K (Set.Icc 0 Z) 0 = 0 ∧ matIterDerivWithin n K (Set.Icc 0 Z) Z = 0) →
      (∀ n : ℕ, 1 ≤ n →
        (∀ z ∈ Set.Icc (0 : ℝ) Z,
          specNorm (matIterDerivWithin n K (Set.Icc 0 Z) z) ≤ C₀ * R₀ ^ n * Mw q n) ∧
        ∫ z in (0 : ℝ)..Z, specNorm (matIterDerivWithin n K (Set.Icc 0 Z) z) ≤
          C₀ * R₀ ^ n * Mw q n) →
      ∀ A : ℝ, 1 ≤ A → ∀ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
        IsPropagator (fun z => (A : ℂ) • K z) U Z →
        specNorm ((1 - groundProj2 (K Z)) * U Z * groundProj2 (K 0)) ≤
          C * Real.exp (-(c * A / Real.log (Real.exp 1 + A) ^ q)) := by sorry

end AdiabaticQPE
