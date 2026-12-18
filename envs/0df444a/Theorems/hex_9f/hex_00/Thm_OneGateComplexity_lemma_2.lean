-- Prove2me | Theorems.hex_9f.hex_00.Thm_OneGateComplexity_lemma_2
-- name    : OneGateComplexity.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:31.342617+00:00
-- url     : https://prove2.me/theorems/9f00e7ab-210c-59f5-913e-8eca3dba1194
-- title:
--   Lemma 2 — greedy selection: $S(\theta)\preceq 2I$ and at least $T/2$ directions with probability $1-e^{-\Omega(T)}$
-- statement:
--   With the greedy selectors $a_j$ of Section 3.2:
--
--   1. (3.4) For every $n$, $T$, every Pauli sequence and every $\theta\in\mathbb T^T$, $S(\theta)=\sum_ja_j(\theta)|X_j(\theta)\rangle\langle X_j(\theta)|\preceq2I_{\mathfrak g_n}$.
--   2. (3.5) There is an absolute constant $c>0$ such that for all $n$ and $1\le T\le2^{n-4}$, $\mathbb P\big[\sum_{j=1}^Ta_j<\frac T2\big]\le e^{-cT}$, the probability being over independent uniform $P_j\in\mathfrak p^\circ_n$ and uniform $\theta_j\in\mathbb T$.
--
--   Differences from the source:
--   - reading: e^{−Ω(T)} (Ω an unspecified absolute constant) → explicit constant a > 0 quantified before n, T (and V); reason: 'absolute constant' and Ω(·) mean constants independent of n, T and V (p. 3); no prefactor
--   - encoding: 1 ≤ T ≤ 2^{n−4} → 4 ≤ n, 1 ≤ T, T ≤ 2^(n − 4) in ℕ; reason: for n < 4 the source range is empty; 4 ≤ n restores this under truncated subtraction; same instances
--   - encoding: for every Pauli sequence and every θ → for every path ω : Fin T → p°_n × 𝕋; reason: a path is exactly a Pauli sequence together with angles
--   - encoding: operators on the real Hilbert space g_n, Loewner order ⪯, |X⟩⟨X|, I_{g_n}, Tr → real D×D matrices GOp n in the orthonormal Pauli basis p°_n of g_n; A ⪯ B as (B − A).PosSemidef; |X⟩⟨X| = vecMulVec (coord X) (coord X); I = 1; Tr = Matrix.trace; reason: eq. (2.1): p°_n is an orthonormal basis of g_n, so the coordinate map is an isometry; same instances
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Lemma 2, p. 8

import Mathlib
import Definitions.hex_4c.hex_4c.Def_OneGateComplexity_PauliRotations

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Lemma 2 (arXiv:2609.17457v1, p. 8), for the greedy selector of Section 3.2.
(3.4) For every Pauli sequence and every `θ`, `S(θ) = Σ_j a_j(θ)|X_j(θ)⟩⟨X_j(θ)| ⪯ 2 I_{g_n}`.
(3.5) There is an absolute `c > 0` such that for all `n` and `1 ≤ T ≤ 2^{n−4}`,
`P[Σ_j a_j < T/2] ≤ e^{−cT}`, the probability over independent uniform Paulis and angles. -/
theorem lemma_2 :
    (∀ (n T : ℕ) (ω : Fin T → NIPauli n × Angle),
      loewnerLE (frameOp (greedyRot ω) (Xrot ω)) ((2 : ℝ) • (1 : GOp n))) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ n T : ℕ, 4 ≤ n → 1 ≤ T → T ≤ 2 ^ (n - 4) →
      (rotLaw n T).real {ω | (selCount (greedyRot ω) : ℝ) < (T : ℝ) / 2} ≤
        Real.exp (-(c * T)) := by sorry

end OneGateComplexity
