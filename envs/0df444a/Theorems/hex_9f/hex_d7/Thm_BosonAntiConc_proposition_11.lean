-- Prove2me | Theorems.hex_9f.hex_d7.Thm_BosonAntiConc_proposition_11
-- name    : BosonAntiConc.proposition_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:32.690458+00:00
-- url     : https://prove2.me/theorems/9fd73c3f-f888-5b6a-9c60-2c98cb8626d4
-- title:
--   Proposition 11 — Beta-moment form of $T_k$ and integral form of $P_2(m,n)$
-- statement:
--   1. For $m\ge1$ and $0\le k\le n$ with $m+k\ge2$, the terms $T_k=\frac{(m+k-1)_k}{(m+n)_k}\,{}_2F_1(-k,n-k+1;2-m-2k;-1)$ of Theorem 6 are moments of the Beta distribution:
--   $$T_k=\mathbb E_{X\sim\mathrm{Beta}(n-k+1,\,m+k-1)}\big[(1-2X)^k\big],$$
--   where $\mathrm{Beta}(\alpha,\beta)$ has density $x^{\alpha-1}(1-x)^{\beta-1}/B(\alpha,\beta)$ on $[0,1]$ and $B(\alpha,\beta)=\Gamma(\alpha)\Gamma(\beta)/\Gamma(\alpha+\beta)$.
--   2. For $n\le m$ with $n+m\ge2$, the average outcome-collision probability has the integral form
--   $$P_2(m,n)=(n+m-1)\int_0^{\pi/2}\cos(\theta)^{n+m-2}\sin\big((n+1)\theta\big)\,d\theta .$$
--
--   The integral form is the starting point of the asymptotic analysis of Theorem 7.
--
--   **Formalization Note** The Beta law is Mathlib's `ProbabilityTheory.betaMeasure`, the Lebesgue measure with the Beta density.
--
--   Differences from the source:
--   - reading: (1 − 2X_n)^k → (1 − 2X)^k with X ∼ Beta(n−k+1, m+k−1); reason: the subscript n is a typographical remnant; X is the Beta variable
--   - encoding: for 0 ≤ k ≤ n → additionally m + k ≥ 2 (and m ≥ 1); reason: Beta(n−k+1, m+k−1) is undefined when m + k − 1 = 0, i.e. at (m, k) = (1, 0); m ≥ 1 is the number of modes
--   - encoding: the integral form of P_2(m, n) → for n ≤ m and n + m ≥ 2; reason: P_2 needs n ≤ m (collision-free input), and the exponent n + m − 2 is negative only at (m, n) = (1, 0), where the right side is undefined
--   - generalization: T_k in the context n ≤ m → the Beta-moment identity for all n ≥ k, also n > m; reason: T_k is a rational expression in m, n, k; the identity is algebraic and does not use n ≤ m
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section E 3, Proposition 11, p. 51 (Eqs. (E78)–(E80)); proof pp. 51–53

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Proposition 11** (integral form of the average outcome collision probability;
arXiv:2604.14323v1, Proposition 11, p. 51).
1. For `0 ≤ k ≤ n`, the term `T_k = (m+k−1)_k/(m+n)_k ₂F₁(−k, n−k+1; 2−m−2k; −1)` is a moment of
   the Beta distribution: `T_k = E_{X∼Beta(n−k+1, m+k−1)}[(1 − 2X)^k]` (whenever the Beta law is
   defined, i.e. `m + k ≥ 2`).
2. For `n ≤ m` (and `n + m ≥ 2`),
   `P₂(m,n) = (n + m − 1) ∫_0^{π/2} cos(θ)^{n+m−2} sin((n+1)θ) dθ`. -/
theorem proposition_11 :
    (∀ m n k : ℕ, 1 ≤ m → k ≤ n → 2 ≤ m + k →
      Tk m n k = ∫ x, (1 - 2 * x) ^ k
        ∂(ProbabilityTheory.betaMeasure ((n : ℝ) - k + 1) ((m : ℝ) + k - 1))) ∧
    (∀ m n : ℕ, n ≤ m → 2 ≤ n + m →
      P2 m n = ((n : ℝ) + m - 1) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (n + m - 2) * Real.sin (((n : ℝ) + 1) * θ)) := by sorry

end BosonAntiConc
