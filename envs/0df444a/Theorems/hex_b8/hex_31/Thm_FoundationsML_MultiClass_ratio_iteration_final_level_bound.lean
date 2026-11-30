-- Prove2me | Theorems.hex_b8.hex_31.Thm_FoundationsML_MultiClass_ratio_iteration_final_level_bound
-- name    : FoundationsML.MultiClass.ratio_iteration_final_level_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:23:57.646466+00:00
-- url     : https://prove2.me/theorems/b83102f4-19af-5b78-bf45-7ac2fddbf38f
-- title:
--   Final variance level $r_{N+1}\le2C^2\varepsilon$ for $N=\lfloor\log_2\log_2\varepsilon^{-1}\rfloor$ (Koltchinskii–Panchenko, proof of Theorem 6)
-- statement:
--   This theorem records the last step of Koltchinskii and Panchenko's proof of Theorem 6: after $N=\lfloor\log_2\log_2\varepsilon^{-1}\rfloor$ iterations, the variance level has dropped to the order of $\varepsilon$.
--
--   Let $C>1$ and $0<\varepsilon\le C^{-4}$, and define the variance levels by
--   $$
--   r_0=1,\qquad r_{k+1}=\min\big\{C\sqrt{r_k\,\varepsilon},\,1\big\}\quad(k\ge0).
--   $$
--   Let $N=\lfloor\log_2\log_2(1/\varepsilon)\rfloor$, where the integer part is taken to be $0$ if $\log_2\log_2(1/\varepsilon)<0$. Then
--   $$
--   r_{N+1}\le2C^2\,\varepsilon .
--   $$
--
--   In the proof of Theorem 6 the induction (Lemma 1) shows that, with high probability, every $f$ in the final class $\mathcal F_{N+1}$ satisfies $P\{f\le\delta_{N,\frac12}\}\le r_{N+1}/2$. The present bound turns this into the conclusion $P\{f\le\delta/2\}\le A\varepsilon$ of the theorem.
--
--   **Formalization Note** The integer part is Lean's `Nat.floor` and $\log_2$ is `Real.logb 2`. The constant $c$ of the paper is made explicit as $2C^2$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 3, proof of Theorem 6, p. 16: 'the choice of N = [log_2 log_2 eps^{-1}] implies that r_{N+1} <= c eps for some c > 0', with r_0 := 1, r_{k+1} = C sqrt(r_k eps) min 1 (p. 12)

import Mathlib

namespace FoundationsML.MultiClass

open Real
theorem ratio_iteration_final_level_bound (C ε : ℝ) (hC1 : 1 < C) (hε0 : 0 < ε)
    (hεC : ε ≤ (C ^ 4)⁻¹) (r : ℕ → ℝ) (hr0 : r 0 = 1)
    (hr : ∀ k, r (k + 1) = min (C * Real.sqrt (r k * ε)) 1) :
    r (⌊Real.logb 2 (Real.logb 2 (1 / ε))⌋₊ + 1) ≤ 2 * C ^ 2 * ε := by sorry

end FoundationsML.MultiClass
