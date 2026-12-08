-- Prove2me | Theorems.hex_86.hex_8f.Thm_WellCondMPF_eq_15_16
-- name    : WellCondMPF.eq_15_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:02.372557+00:00
-- url     : https://prove2.me/theorems/868ffea7-3de9-5495-a7c6-7739c5093452
-- title:
--   Eqs. (15)-(16) ($r$ steps: error $\le\epsilon_{t/r}r(1+\epsilon_{t/r})^{r-1}$, at most $\epsilon$ for $r\ge t\lambda\max\{\cdot,1/\log2\}$)
-- statement:
--   Let $h_1,\dots,h_N$ be Hermitian operators on a finite-dimensional complex Hilbert space, $H=\sum_ih_i$, $\lambda=\sum_i\|h_i\|$, $m\ge1$ and $(\vec k,\vec a)$ an order-$2m$ multiproduct formula, with $\epsilon_\Delta$ as in Eq. (14).
--
--   1. (15) For every real $t$ and every integer $r\ge1$: $\big\|U_{\vec k}(t/r)^r-e^{-iHt}\big\|\le\epsilon_{t/r}\,r\,(1+\epsilon_{t/r})^{r-1}$.
--   2. (16) For $t\ge0$, $0<\epsilon\le1$ and every integer $r\ge1$ with
--   $$r\ge t\lambda\max\Big\{\Big(\frac{8t\lambda\|\vec a\|_1}{\epsilon(2m+1)!}\Big)^{1/(2m)},\frac{1}{\log 2}\Big\},$$
--   the bound of (15) satisfies $\epsilon_{t/r}\,r\,(1+\epsilon_{t/r})^{r-1}\le\epsilon$, and hence $\big\|U_{\vec k}(t/r)^r-e^{-iHt}\big\|\le\epsilon$.
--
--   Differences from the source:
--   - reading: 'with the choice r = tλ max{(8tλ‖a‖_1/(ε(2m+1)!))^{1/(2m)}, 1/log 2}' (a real number) → every integer r ≥ 1 at least that value; reason: r = t/Δ counts steps and U_k(t/r)^r needs an integer r; the printed value is not an integer in general, and the argument only uses r ≥ the value (tλ/r ≤ log 2 and the first entry of the max)
--   - generalization: evolution time t > 0 → t ≥ 0 in (16) and any real t in (15); reason: t > 0 is an instance; at t = 0 both sides are trivial
--   - reading: order-2m multiproduct formula Eq. (3) → positive integer exponents k_j and real a_j solving the m rows of system (4) (IsMPF); reason: the paper reduces the order condition of Eq. (3) to system (4) on p. 2 ('all lower order error terms may be canceled by choices of coefficients a_j that solve' (4))
--   - reading: order-2m multiproduct formula, m a positive integer (the displayed system (4) always has the row Σ_j a_j = 1) → hypothesis 1 ≤ m; reason: for m = 0 the m × M system (4) has no rows and the statement fails (a = 0 gives error 1); the paper's orders are 2m ≥ 2, the base U_2 itself being order 2
--   - encoding: Hermitian matrices h_j (Hamiltonian terms) on a finite-dimensional complex Hilbert space, operator norm → self-adjoint continuous linear maps h_j : E →L[ℂ] E on a finite-dimensional complex inner product space E, with the operator norm and NormedSpace.exp; reason: same operators and norms; E of any finite dimension, N any number of terms
-- source:
--   Low, Kliuchnikov, Wiebe, Well-conditioned multiproduct Hamiltonian simulation, arXiv:1907.11679v2, Eqs. (15)-(16), p. 4

import Mathlib
import Definitions.hex_18.hex_00.Def_WellCondMPF_Multiproduct
import Definitions.hex_f7.hex_be.Def_WellCondMPF_Remainder

set_option autoImplicit false

namespace WellCondMPF

/-- **Eqs. (15)-(16)** (`r` multiproduct steps; arXiv:1907.11679v2, Eqs. (15)-(16), p. 4). Let
`h_1, …, h_N` be Hermitian operators on a finite-dimensional complex Hilbert space,
`H = Σ_i h_i`, `λ = Σ_i ‖h_i‖`, `m ≥ 1` and `(k, a)` an order-`2m` multiproduct formula.
1. (15) For every real `t` and integer `r ≥ 1`,
   `‖U_k(t/r)^r − e^{−iHt}‖ ≤ ε_{t/r} r (1 + ε_{t/r})^{r−1}`.
2. (16) For `t ≥ 0`, `0 < ε ≤ 1` and every integer
   `r ≥ tλ max{(8tλ‖a‖_1/(ε(2m+1)!))^{1/(2m)}, 1/log 2}`, `r ≥ 1`, the bound of (15) is at most
   `ε`, and so is the error `‖U_k(t/r)^r − e^{−iHt}‖`. -/
theorem eq_15_16 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {N : ℕ} (h : Fin N → (E →L[ℂ] E)) (hh : ∀ i, IsSelfAdjoint (h i))
    (m : ℕ) (hm : 1 ≤ m) {M : ℕ} (k : Fin M → ℕ) (a : Fin M → ℝ) (hka : IsMPF m k a) :
    (∀ (t : ℝ) (r : ℕ), 1 ≤ r →
      ‖mpf h k a (t / r) ^ r - evol (hamiltonian h) t‖ ≤
        epsStep (lam h) (condNum a) m (t / r) * r *
          (1 + epsStep (lam h) (condNum a) m (t / r)) ^ (r - 1)) ∧
    (∀ (t ε : ℝ) (r : ℕ), 0 ≤ t → 0 < ε → ε ≤ 1 → 1 ≤ r →
      t * lam h * max ((8 * t * lam h * condNum a / (ε * ((2 * m + 1).factorial : ℝ))) ^
          (1 / (2 * (m : ℝ)))) (1 / Real.log 2) ≤ r →
      epsStep (lam h) (condNum a) m (t / r) * r *
          (1 + epsStep (lam h) (condNum a) m (t / r)) ^ (r - 1) ≤ ε ∧
        ‖mpf h k a (t / r) ^ r - evol (hamiltonian h) t‖ ≤ ε) := by sorry

end WellCondMPF
