-- Prove2me | Theorems.hex_4f.hex_c9.Thm_StochGameMemory_general_memory_bound
-- name    : StochGameMemory.general_memory_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:22:08.043394+00:00
-- url     : https://prove2.me/theorems/4fc97ba8-fc17-54f5-8923-1ab7f77f4ee8
-- title:
--   Memory growth of $\sigma_{\varepsilon,M,\lambda}$: $E s_i\le M+2(i-1)$
-- statement:
--   Consider the encoded memory law of $\sigma_{\varepsilon,M,\lambda}$ (`encUpdate`) with $\varepsilon,M>0$, any discount-rate function, any level map $\kappa$ and encoding with $\kappa(\mathrm{enc}(k,z))=k$, any payoff estimate whose drift $\hat x-v_{\lambda(s)}(z')+\varepsilon/2$ is at most $2$, any initial memory $m_1$ of level $0$, any action rule of Player 1 and any strategy $\tau$ of Player 2. Let $s_i=\gamma^{\kappa(m_i)}M$ with $\gamma=1+\varepsilon/9$. Then for every stage $i\ge1$ and level $k$,
--   $$E\,s_i\le M+2(i-1),\qquad P\big(\kappa(m_i)\ge k\big)\le\frac{M+2(i-1)}{\gamma^kM}.$$
--
--   This is the Markov-inequality estimate behind Lemma 1 and inequality (6) of Theorem 1.
-- source:
--   Hansen, Ibsen-Jensen, Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, proof of Lemma 1, pp. 11-12 (PDF 12-13)

import Mathlib
import Definitions.hex_cb.hex_6e.Def_StochGameMemory_GenUpdate

open MeasureTheory ProbabilityTheory Finset

namespace StochGameMemory

/-- Memory growth of `σ_{ε,M,λ}` (proof of Lemma 1, p. 11-12, PDF 12-13), for the encoded memory
law `encUpdate` with any drift estimate whose drift is at most `2`, any initial memory of level
`0` and any action rules of the two players: the expected scale `s_i = γ^{κ(m_i)} M` grows by at
most `2` per stage, `E s_i ≤ M + 2(i − 1)`, hence by Markov's inequality
`P(κ(m_i) ≥ k) ≤ (M + 2(i − 1))/(γ^k M)`. -/
theorem general_memory_bound
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (ε M : ℝ) (hε0 : 0 < ε) (hM : 0 < M) (lamf : ℝ → ℝ)
    (κ : ℕ → ℕ) (enc : ℕ → Z → ℕ) (xhat : Z → ℕ → I → J → ℝ)
    (hκ : ∀ k z, κ (enc k z) = k)
    (hdrift : ∀ z m a b z', xhat z m a b - Γ.discValue (lamf (sOf ε M (κ m))) z' + ε / 2 ≤ 2)
    (m₁ : ℕ) (hm₁ : κ m₁ = 0) (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (z₁ : Z)
    (P : Measure (Play Z ℕ I J))
    (hP : P = Γ.playMeasure m₁ (Γ.encUpdate ε M lamf κ enc xhat) act τ z₁) :
    (∀ i : ℕ, 1 ≤ i → ∫ ω, sOf ε M (κ (memAt ω i)) ∂P ≤ M + 2 * ((i : ℝ) - 1)) ∧
    (∀ i k : ℕ, 1 ≤ i → P {ω | k ≤ κ (memAt ω i)} ≤
      ENNReal.ofReal ((M + 2 * ((i : ℝ) - 1)) / (gammaEps ε ^ k * M))) := by sorry

end StochGameMemory
