-- Prove2me | Theorems.hex_6a.hex_1a.Thm_QSpeedupDepth_proposition_9_1
-- name    : QSpeedupDepth.proposition_9_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:46.83995+00:00
-- url     : https://prove2.me/theorems/6a1afe55-5938-5c5a-a8cf-9dcc30807376
-- title:
--   Proposition 9.1 (p. 36): Simulate's progress measure drops in expectation by the queried weight
-- statement:
--   For every $t$-query algorithm, restriction $\pi$ and coordinate $k$ free in $\pi$, with $W_i(\pi)$ the restricted weights ($0$ on fixed coordinates, $\mathbb E[W_i(x)\mid x\text{ consistent with }\pi]$ otherwise) and $P(\pi)=\sum_iW_i(\pi)$:
--   $$\tfrac12\big(P(\pi\cup\{x_k=0\})+P(\pi\cup\{x_k=1\})\big)=P(\pi)-W_k(\pi).$$
--   Since $x_k$ is uniform given $\pi$, this is $\mathbb E[P_j\mid\pi_{j-1}=\pi]=P_{j-1}-\eta_j$ for Simulate's queried index $k=i_j$, $\eta_j=W_{i_j}(\pi_{j-1})$; when no index is queried $P_j=P_{j-1}$ and $\eta_j=0$.
--
--   Differences from the source:
--   - generalization: E[P_j | π_{j−1} = π_{j−1}] = P_{j−1} − η_j along Simulate's random path → the one-step identity for every restriction π and every free coordinate k; reason: specializes to the source at k = i_j, the free coordinate Simulate queries, whose next value is uniform given π; the no-query case is the identity P_j = P_{j−1}
--   - encoding: t-query quantum algorithm → ParallelQueryAlg N 1 t (1-parallel, t rounds); reason: a sequential t-query algorithm is a 1-parallel t-round algorithm (the paper's convention, §4 p. 7 and Claim A.1's proof p. 49)
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Proposition 9.1, p. 36

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_4c.hex_f3.Def_QSpeedupDepth_Restrictions

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Proposition 9.1** (Simulate makes progress in expectation; arXiv:2608.19158v1, p. 36). With
`P(π) = Σ_i W_i(π)`, querying a free coordinate `k` at `π` (the next answer `x_k` uniform given `π`)
gives `E[P(π ∪ {x_k = b})] = P(π) − W_k(π)`; i.e. `E[P_j | π_{j−1} = π] = P_{j−1} − η_j` with
`η_j = W_{i_j}(π_{j−1})`. -/
theorem proposition_9_1 : ∀ (N t : ℕ) (A : ParallelQueryAlg N 1 t) (π : Restr N) (k : Fin N),
    π k = none →
      (A.Ppi (π.extend k false) + A.Ppi (π.extend k true)) / 2 = A.Ppi π - A.Wpi π k := by sorry

end QSpeedupDepth
