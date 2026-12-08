-- Prove2me | Theorems.hex_83.hex_3c.Thm_WeldedTreeHard_theorem_3_10
-- name    : WeldedTreeHard.theorem_3_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:21.836481+00:00
-- url     : https://prove2.me/theorems/833cc360-1059-5eb1-b701-ae83ff0cf47e
-- title:
--   Theorem 3.10 — standard-oracle pathfinding: p_wt = O(p_cpWT + q⁶/N^{1/4}) for 1 ≤ q ≤ √N/100
-- statement:
--   There is an absolute constant $C>0$ such that for every even $n$, every welded tree with a proper coloring and every algorithm $\mathcal A$ with $1\le q\le\sqrt N/100$ queries (any finite workspace, any output map): $p_{wt}\le C\,(p_{cpWT}+q^6/N^{1/4})$, where $p_{wt}$ is the success probability of Algorithm 3.8 ($\sigma\sim D_{prod}$; the verifier accepts the output candidate path iff $F^{(wt)}_\sigma(l_{i-1},\alpha_i)=l_i$ for all $i$, $l_m$ is the exit and $x_{path}\in R_{vis}$) and $p_{cpWT}=\|\Pi_R|\psi^{(cpWT)}_{A,q}\rangle\|^2$ (Algorithm 3.9). ($q\ge1$ is the standing assumption of p. 6.)
--
--   Differences from the source:
--   - reading: O(p_cpWT + q^6/N^{1/4}) → one absolute constant C > 0 chosen before n, the instance, q (or t, m), the algorithm, its workspace and its output map; reason: the standard meaning of O(·); the proof uses only absolute constants (planning brief, standing assumption)
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - encoding: labels l ∈ [0, M] in the query registers and the answer l' ⊕ F(l, α) → (2n+1)-bit strings (published oracleFn/QReg); strings encoding a number > M are answered by the identity; reason: the XOR needs a bit-string encoding; on labels in [0, M] the oracle is unchanged
--   - encoding: the algorithm outputs x_path → an output map from the final measurement outcome to the list of steps (α_i, l_i); reason: every classical read-out of the measured outcome is such a map
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Theorem 3.10, p. 20

import Mathlib
import Definitions.hex_46.hex_9e.Def_WeldedTreeHard_Paths

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Theorem 3.10** (Miloschewsky–Podder, arXiv:2609.20651v1, Theorem 3.10, p. 20). For any algorithm `A`
which makes `q ≤ √N/100` queries, `p_wt = O(p_cpWT + q^6/N^{1/4})`.

**Formalization Note.** `p_wt` is the success probability of Algorithm 3.8 (`σ ∼ D_prod`; the output map
`out` reads the colored candidate path off the measured outcome; Step 3 accepts iff
`F^{(wt)}_σ(l_{i−1}, α_i) = l_i` for all `i`, `l_m` is the exit label and `x_path ∈ R_vis`), and
`p_cpWT = ‖Π_R |ψ^{(cpWT)}_{A,q}⟩‖²` (Algorithm 3.9). `O(·)` is one absolute constant chosen first; `q ≥ 1`
is the standing assumption of Section 2 (p. 6); `n` is even (Section 3.1), `l = n/2`. -/
theorem theorem_3_10 :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Even n →
      ∀ G : WeldedInstance n, G.IsValid →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (q : ℕ), 1 ≤ q →
        (q : ℝ) ≤ Real.sqrt (2 ^ n) / 100 →
      ∀ (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
        (out : QReg n × W → List (Fin 3 × Qubits (2 * n + 1))),
        pWt38 (n / 2) G A out ≤
          C * (pCpWT (n / 2) G A + (q : ℝ) ^ 6 / (2 ^ n : ℝ) ^ ((1 : ℝ) / 4)) := by sorry

end WeldedTreeHard
