-- Prove2me | Theorems.hex_80.hex_f5.Thm_FoundationsML_MultiClass_levy_distance_integral_difference_bound
-- name    : FoundationsML.MultiClass.levy_distance_integral_difference_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:00:38.450683+00:00
-- url     : https://prove2.me/theorems/80f50734-0811-51d2-9f41-4c03d6a550ee
-- title:
--   $\big|\int_{-M}^M(F-G)\big|\le(2M+1)\,L(F,G)$ for distribution-type $F,G$ (Koltchinskii–Panchenko, bound (4.6))
-- statement:
--   In the proof of their Theorem 7, Koltchinskii and Panchenko use the bound
--
--   $$
--   \Big|\int_{-M}^{M}t\,d(F-G)(t)\Big|\le c\,L(F,G),
--   $$
--
--   valid with a constant $c=c(M)$ for any two distribution functions on $[-M,M]$. Here $L$ is the Lévy distance, $L(F,G)=\inf\{\varepsilon>0:F(t)\le G(t+\varepsilon)+\varepsilon,\ G(t)\le F(t+\varepsilon)+\varepsilon\ \forall t\}$. Integrating by parts, $\int_{-M}^{M}t\,dF(t)=M-\int_{-M}^{M}F(t)\,dt$ for a distribution function $F$ on $[-M,M]$, so the bound is equivalent to the statement proved here with the explicit constant $c=2M+1$:
--
--   Let $F,G:\mathbb R\to[0,1]$ be nondecreasing and $M\ge0$. Then
--
--   $$
--   \Big|\int_{-M}^{M}\big(F(t)-G(t)\big)\,dt\Big|\ \le\ (2M+1)\,L(F,G).
--   $$
--
--   Applied to $F_{n,f}$ and $F_f$ for the clipped class $\mathcal F_M$, this gives $\|P_n-P\|_{\mathcal F_M}\le c\sup_fL(F_{n,f},F_f)$. Hence uniform convergence of empirical margin distributions in Lévy distance implies the Glivenko–Cantelli property of $\mathcal F_M$, which is the implication (ii) $\Rightarrow$ (i) of Theorem 7.
--
--   **Formalization Note** The integral is the interval integral over $[-M,M]$. Monotone functions are interval integrable, so no further measurability assumption is needed.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 4, proof of Theorem 7, p. 19: the bound |int_{-M}^{M} t d(F - G)(t)| <= c L(F, G) for distribution functions on [-M, M], used in (4.6); integrated-by-parts form with explicit constant c = 2M + 1

import Mathlib

namespace FoundationsML.MultiClass

open intervalIntegral in
theorem levy_distance_integral_difference_bound (F G : ℝ → ℝ) (hF : Monotone F) (hG : Monotone G)
    (hF01 : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (hG01 : ∀ t, 0 ≤ G t ∧ G t ≤ 1) (M : ℝ) (hM : 0 ≤ M) :
    |∫ t in (-M)..M, (F t - G t)| ≤
      (2 * M + 1) * sInf {ε : ℝ | 0 < ε ∧ ∀ t, F t ≤ G (t + ε) + ε ∧ G t ≤ F (t + ε) + ε} := by sorry

end FoundationsML.MultiClass
