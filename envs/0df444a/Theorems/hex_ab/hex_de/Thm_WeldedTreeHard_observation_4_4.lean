-- Prove2me | Theorems.hex_ab.hex_de.Thm_WeldedTreeHard_observation_4_4
-- name    : WeldedTreeHard.observation_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:06.360416+00:00
-- url     : https://prove2.me/theorems/abde5d66-ff6d-5ab7-bfb4-a36cb3054d76
-- title:
--   Observation 4.4 — after q fresh queries |L| ≤ 2q, |C| ≤ q and |Supp(I)| ≤ |L| + 4|C| ≤ 6q
-- statement:
--   For even $n\ge16$, a welded tree with a proper coloring and an algorithm with $q\ge1$ queries to $\widetilde{cpWT}$: every database $I=(L,C)$ in the support of the final state satisfies $|L|\le2q$, $|C|\le q$ and $|Supp(I)|\le|L|+4|C|\le6q$.
--
--   Differences from the source:
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Observation 4.4, p. 25

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Observation 4.4** (Miloschewsky–Podder, arXiv:2609.20651v1, Observation 4.4, p. 25). After `q` applications
of `c̃pWT`, every database in the support of the state `|ψ_q⟩` satisfies `|L| ≤ 2q` and `|C| ≤ q`. Hence,
`|Supp(I)| ≤ |L| + 4|C| ≤ 6q`.

**Formalization Note.** `|ψ_q⟩ = A_q c̃pWT ⋯ c̃pWT A_0 |0⟩_A |⊥⟩_I` for any algorithm with `q ≥ 1` queries;
`|C| = Σ_b |C_b|`. `n ≥ 16` even, any valid welded tree, `l = n/2`. -/
theorem observation_4_4 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) :
    ∀ p, psiFresh (n / 2) G A p ≠ 0 →
      p.2.1.size ≤ 2 * q ∧ edgeSize p.2.2 ≤ q ∧
        (supp p.2).card ≤ p.2.1.size + 4 * edgeSize p.2.2 ∧ (supp p.2).card ≤ 6 * q := by sorry

end WeldedTreeHard
