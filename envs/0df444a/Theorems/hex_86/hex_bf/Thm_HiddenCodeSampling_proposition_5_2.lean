-- Prove2me | Theorems.hex_86.hex_bf.Thm_HiddenCodeSampling_proposition_5_2
-- name    : HiddenCodeSampling.proposition_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:32.430376+00:00
-- url     : https://prove2.me/theorems/86bf13dd-7313-533c-930e-848b30064d93
-- title:
--   Proposition 5.2 — reweighting spoofers need $\exp(\Omega(n\epsilon^4))$ raw Pauli proposals
-- statement:
--   There are constants $\epsilon_0>0$ and $c>0$ such that the following holds for every $\epsilon\in(0,\epsilon_0]$, every $W\ge4$ and every MeanTest tolerance $\tau\le\epsilon^2/8$. On every $L\times L$ square torus ($L\ge3$, $n=2L^2$) with angles satisfying the conditions of Theorem 4.3, consider a spoofer that draws at most $T$ independent raw Pauli proposals and submits a nonempty batch of these strings, unchanged (with arbitrary repetitions and weights, chosen with unlimited computation). Then
--
--   $$
--   \Pr[\text{MeanTest accepts}]\ \le\ T\,e^{-cn\epsilon^4}. \qquad (54)
--   $$
--
--   Consequently, if the acceptance probability is at least $p_0>0$, then $T\ge p_0\,e^{cn\epsilon^4}$: passing with constant probability requires $T=\exp(\Omega(n\epsilon^4))$ proposals.
--
--   The bound is stated for the most permissive such spoofer: the probability, over $T$ independent proposals, that some nonempty batch drawn from the pool passes MeanTest.
--
--   Differences from the source:
--   - generalization: any spoofer using at most $T$ independent proposals (possibly stopping adaptively) and submitting a nonempty batch drawn from its pool → the probability that a pool of $T$ independent proposals admits some nonempty batch of pool strings passing MeanTest; reason: every such spoofer passes only on pools admitting a passing batch, and an adaptively stopping spoofer uses a prefix of $T$ independent proposals
--   - generalization: 'a constant $c>0$, independent of $n$', for a fixed $\epsilon$ → one $c>0$ chosen before $\epsilon$, $W$, $\tau$, $L$ and the angles; reason: the proof's $c$ (from $m=\Theta(n)$ separated faces and Hoeffding's $e^{-m\epsilon^4/128}$) depends on none of them
--   - reading: 'with sufficiently small fixed ϵ > 0' → $\exists\epsilon_0>0\ \forall\epsilon\in(0,\epsilon_0]$; reason: the definition of 'sufficiently small'
--   - reading: 'passing with constant probability requires $T=\exp(\Omega(n\epsilon^4))$' → $p_0\le\Pr[\text{accept}]$ with $p_0>0$ implies $T\ge p_0e^{cn\epsilon^4}$; reason: the quantitative content of the 'Consequently' clause
--   - reading: the square torus as a simple graph → $L\ge3$, $n=2L^2$; reason: Section 2.2
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 5.3.1, pp. 25-27 (PDF 25-27), Proposition 5.2, Eq. (54)

import Mathlib
import Definitions.hex_3b.hex_6c.Def_HiddenCodeSampling_CoherentNoise

namespace HiddenCodeSampling

/-- **Proposition 5.2 (Exponential proposal cost)** (arXiv:2510.05262v2, pp. 25–27). There are
`ϵ₀ > 0` and `c > 0` such that for every `ϵ ∈ (0, ϵ₀]`, every `W ≥ 4`, every tolerance `τ ≤ ϵ²/8`,
every `L × L` square torus (`L ≥ 3`, `n = 2L²`), all angles satisfying the conditions of Theorem 4.3,
and every number `T` of independent raw Pauli proposals, the probability that some nonempty batch
made of pool strings passes MeanTest is at most `T exp(−c n ϵ⁴)` (54); consequently a success
probability `p₀ > 0` requires `T ≥ p₀ exp(c n ϵ⁴)`. -/
theorem proposition_5_2 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ W : ℕ, 4 ≤ W → ∀ τ : ℝ, τ ≤ ε ^ 2 / 8 →
        ∀ L : ℕ, 3 ≤ L → ∀ (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ), AngleConditions ε α θ →
          ∀ T : ℕ,
            poolPassProb α θ W τ T ≤ (T : ℝ) * Real.exp (-(c * (2 * (L : ℝ) ^ 2) * ε ^ 4)) ∧
            ∀ p₀ : ℝ, 0 < p₀ → p₀ ≤ poolPassProb α θ W τ T →
              p₀ * Real.exp (c * (2 * (L : ℝ) ^ 2) * ε ^ 4) ≤ (T : ℝ) := by sorry

end HiddenCodeSampling
