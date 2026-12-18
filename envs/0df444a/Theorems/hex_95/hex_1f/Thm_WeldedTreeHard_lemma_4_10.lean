-- Prove2me | Theorems.hex_95.hex_1f.Thm_WeldedTreeHard_lemma_4_10
-- name    : WeldedTreeHard.lemma_4_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:47.415285+00:00
-- url     : https://prove2.me/theorems/951f1c5d-2aca-5eb4-8177-617819a33536
-- title:
--   Lemma 4.10 — valley shape: last-addition times along a simple path decrease to a unique minimum and then increase
-- statement:
--   For even $n\ge16$, a welded tree with a proper coloring, a $q$-query algorithm ($q\ge1$) with $\widetilde{cpWT}$, a basis history $h$ and every simple path $P$ (no repeated edge) of length $m=|P|\ge1$ on $\hat G(I_T)$ with edges $e_1,\dots,e_m$: there is a unique $j\in[m]$ with $\lambda_h(e_1)>\cdots>\lambda_h(e_j)<\lambda_h(e_{j+1})<\cdots<\lambda_h(e_m)$.
--
--   Differences from the source:
--   - encoding: a simple path P = {v_0, e_1, …, e_m, v_m} (Definition 4.9) → a walk in Ĝ(I_T) without repeated edges (a trail) of length m ≥ 1; reason: m = 0 is excluded: then [|P|] is empty and the lemma has no content
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 4.10 (Valley Shape), p. 26

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 4.10** (Valley Shape; Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.10, p. 26). For any simple
path `P` on `Ĝ(I_T)` of a basis history `h`, there exists a unique `j ∈ [|P|]` such that
`λ_h(e_1) > ⋯ > λ_h(e_{j−1}) > λ_h(e_j) < λ_h(e_{j+1}) < ⋯ < λ_h(e_m)`.

**Formalization Note.** A simple path (Definition 4.9) is a walk in `Ĝ(I_T)` with no repeated edge (a
trail); its length `m = |P|` is at least `1` (for `m = 0` there is no `j ∈ [0]`). `e_i` is the `i`-th edge
(1-based), `λ_h` the last-addition time (Definition 4.8). For any basis history of a `q`-query algorithm
(`q ≥ 1`) with `c̃pWT`, `T = 8q + 1`; `n ≥ 16` even, `l = n/2`. -/
theorem lemma_4_10 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (h : ℕ → (QReg n × W) × Db (n / 2) G)
    (hh : IsBasisHistory (n / 2) G A h) (u v : ℕ)
    (P : (logGraph (h (numSteps q)).2).Walk u v) (hP : P.IsTrail) (hlen : 1 ≤ P.length) :
    let lam : ℕ → ℕ := fun i => lastAdd (n / 2) G q h (P.edges.getD (i - 1) s(0, 0))
    ∃! j : ℕ, 1 ≤ j ∧ j ≤ P.length ∧
      (∀ i, 1 ≤ i → i + 1 ≤ j → lam (i + 1) < lam i) ∧
      (∀ i, j ≤ i → i + 1 ≤ P.length → lam i < lam (i + 1)) := by sorry

end WeldedTreeHard
