-- Prove2me | Theorems.hex_b8.hex_09.Thm_WeldedTreeHard_lemma_3_5
-- name    : WeldedTreeHard.lemma_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:38.696674+00:00
-- url     : https://prove2.me/theorems/b809b2d2-e84d-57ad-ad1b-0195285ecdf7
-- title:
--   Lemma 3.5 — bounded growth of cpWT: after q queries |L| ≤ 2q and |C| ≤ q on the support of the final state
-- statement:
--   For every even $n$, every welded tree with a proper coloring and every algorithm with $q\ge1$ queries to $cpWT$, $\Pi_{\le2q,L}\Pi_{\le q,C}|\psi_{A,q}\rangle=|\psi_{A,q}\rangle$: every database $(L,C)$ in the support of the final state has $|L|\le2q$ and $|C|=\sum_b|C_b|\le q$.
--
--   Differences from the source:
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 3.5 (Bounded growth of cpWT), p. 18

import Mathlib
import Definitions.hex_46.hex_9e.Def_WeldedTreeHard_Paths

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 3.5** (Bounded growth of cpWT; Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 3.5, p. 18). After
`q` queries to `cpWT`, the sizes of the databases `L` and `C` in the support of the final state are bounded
by `2q` and `q` respectively. Formally, `Π_{≤2q,L} Π_{≤q,C} |ψ_{A,q}⟩ = |ψ_{A,q}⟩`.

**Formalization Note.** `|ψ_{A,q}⟩ = A_q cpWT ⋯ cpWT A_0 |0⟩_A |⊥⟩_I` for any algorithm with `q ≥ 1` queries
and finite workspace (published `cpWT` at `l = n/2`); `|C| = Σ_b |C_b|`. The strict bounds `2q`, `q` are
stated (not footnote 2's `4q`, `2q`). -/
theorem lemma_3_5 (n : ℕ) (hn : Even n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) :
    (diagProj fun p : (QReg n × W) × Db (n / 2) G => p.2.1.size ≤ 2 * q)
        ((diagProj fun p : (QReg n × W) × Db (n / 2) G => edgeSize p.2.2 ≤ q)
          (psiCpWT (n / 2) G A)) =
      psiCpWT (n / 2) G A := by sorry

end WeldedTreeHard
