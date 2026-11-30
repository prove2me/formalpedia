-- Prove2me | Theorems.hex_be.hex_9c.Thm_LCAntiConc_lemma_4_11_gaussian
-- name    : LCAntiConc.lemma_4_11_gaussian
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T10:15:19.634384+00:00
-- url     : https://prove2.me/theorems/be9cd9b1-2091-534b-8690-4d0e6e4231f3
-- title:
--   Gaussian univariate polynomial majorant with quadratic degree bound
-- statement:
--   Fix a Gaussian weight $w(t)=e^{-at^2}$ with $0<a\le1$. For small $\delta>0$ there is a square of an even real polynomial that is at least one on $[-\delta,\delta]$. Its $w$-weighted integral is at most $C\delta$, and its weighted derivatives of orders $0,1,2$ are bounded by $C\delta^{-r}$. Its degree is at most $C/(a\delta^2)$. The constants $C$ and the upper limit on $\delta$ are universal. This is the Gaussian conjunct of Lemma 4.11.
-- source:
--   Stefan Tiegel, Dimension-Independent Anti-Concentration Certificates for Log-Concave Distributions, STOC 2027 submission (manuscript sha256 7164444e9fa51f247fa845009f69b75f9250de4aba889eb2a34db4b7d8657892), Lemma 4.11, Gaussian weight, Eqs. (4.22)–(4.23), manuscript p. 28 (PDF p. 30), proof in Appendix C.1, manuscript pp. 47–48 (PDF pp. 49–50); paired statement https://prove2.me/theorems/39e58224-b9c6-42b9-bb52-0d4c502a40be.

import Mathlib

namespace LCAntiConc

open MeasureTheory

theorem lemma_4_11_gaussian :
    ∃ C > 0, ∃ δ₀ > 0, ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ q : Polynomial ℝ,
        (∃ p : Polynomial ℝ, (∀ t, p.eval (-t) = p.eval t) ∧ q = p ^ 2) ∧
        (∀ t, q.eval (-t) = q.eval t) ∧ (∀ t, 0 ≤ q.eval t) ∧ (∀ t, |t| ≤ δ → 1 ≤ q.eval t) ∧
        ∫ t, q.eval t * Real.exp (-a * t ^ 2) ≤ C * δ ∧
        (∀ r : ℕ, r ≤ 2 → ∀ t, |((⇑Polynomial.derivative)^[r] q).eval t| ≤
          C * δ ^ (-(r : ℤ)) * (Real.exp (-a * t ^ 2))⁻¹) ∧
        (q.natDegree : ℝ) ≤ C / (a * δ ^ 2) := by sorry

end LCAntiConc
