-- Prove2me | Theorems.hex_bd.hex_3e.Thm_AutobidInapprox_responsive_forces_M
-- name    : AutobidInapprox.responsive_forces_M
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:36:49.166214+00:00
-- url     : https://prove2.me/theorems/bd3eac05-8ef8-5ca8-aed1-cd118e157da6
-- title:
--   Responsiveness forces the maximal multiplier
-- statement:
--   This is the step in the proof of Theorem 4.9 where responsiveness (Definition 4.7, Item 3) drives the clause autobidder to the maximal multiplier.
--
--   Let $M>0$, $\varepsilon>0$ and $\mu<1$. Set the safe multiplier and the response parameter $s$ as in the proof:
--   $$m_{\rm safe}=\frac{(1-\mu)M}{1+\varepsilon},\qquad 1+cs=\frac{1+\varepsilon}{1-\mu}.$$
--   Let $t_1<T$, and let multipliers $m_\tau\le M$ satisfy the responsiveness inequality (10) on $(t_1,T]$:
--   $$\frac{1}{T-t_1}\sum_{\tau=t_1+1}^{T}m_\tau\;\ge\;\min\{M,(1+cs)\,m_{\rm safe}\}.$$
--   Then $m_\tau=M$ for every $\tau\in(t_1,T]$.
--
--   The parameters make the threshold $(1+cs)m_{\rm safe}$ equal to $M$. An average of numbers at most $M$ is at least $M$ only if every number equals $M$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, p. 36 (application of (10) with m_safe,C = (1-μ)M/(1+ε) and (1+cs) = (1+ε)/(1-μ))

import Mathlib

namespace AutobidInapprox
/-- **Responsiveness forces the maximal multiplier** (arXiv:2602.09110v1, proof of Theorem 4.9,
p. 36). With `m_safe = (1 − μ) M/(1 + ε)` and `1 + c s = (1 + ε)/(1 − μ)`, if the multipliers
`m τ ≤ M` of the clause autobidder satisfy the responsiveness inequality (10) on `(t₁, T]`, namely
`(1/(T − t₁)) Σ_{τ = t₁+1}^{T} m τ ≥ min{M, (1 + c s) m_safe}`, then `m τ = M` for every
`τ ∈ (t₁, T]`. -/
theorem responsive_forces_M (M ε μ c s msafe : ℝ) (hM : 0 < M) (hε : 0 < ε) (hμ : μ < 1)
    (hsafe : msafe = (1 - μ) * M / (1 + ε)) (hcs : 1 + c * s = (1 + ε) / (1 - μ))
    (t₁ T : ℕ) (hT : t₁ < T) (m : ℕ → ℝ) (hmM : ∀ τ ∈ Finset.Ioc t₁ T, m τ ≤ M)
    (h10 : (1 / ((T : ℝ) - t₁)) * ∑ τ ∈ Finset.Ioc t₁ T, m τ ≥ min M ((1 + c * s) * msafe)) :
    ∀ τ ∈ Finset.Ioc t₁ T, m τ = M := by sorry

end AutobidInapprox
