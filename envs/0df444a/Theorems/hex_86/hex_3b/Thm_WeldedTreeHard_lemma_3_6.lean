-- Prove2me | Theorems.hex_86.hex_3b.Thm_WeldedTreeHard_lemma_3_6
-- name    : WeldedTreeHard.lemma_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:51.151281+00:00
-- url     : https://prove2.me/theorems/863bb29a-e22b-564c-a588-25f211d52b94
-- title:
--   Lemma 3.6 — fundamental lemma for cpWT: ‖Π^wt_AI ψ‖ ≤ ‖Π^cpWT_AI ψ‖ + O(m/N^{1/4}) when q + m ≤ √N/8
-- statement:
--   There is an absolute constant $C>0$ such that for every even $n$, every welded tree with a proper coloring, every algorithm with $q\ge1$ queries to $cpWT$ whose output path register holds candidate paths of length at most $m$, with $q+m\le\sqrt N/8$: $\|\Pi^{wt}_{AI}|\psi^{(cpWT)}_{A,q}\rangle\|\le\|\Pi^{cpWT}_{AI}|\psi^{(cpWT)}_{A,q}\rangle\|+C\,m/N^{1/4}$, with $\Pi^{cpWT}_{AI}$, $\Pi^{wt}_{AI}$ the verification operators (30), (31).
--
--   Differences from the source:
--   - reading: O(m/N^{1/4}) → one absolute constant C > 0 chosen before n, the instance, q (or t, m), the algorithm, its workspace and its output map; reason: the standard meaning of O(·); the proof uses only absolute constants (planning brief, standing assumption)
--   - reading: the output path register |l_0, α_1, …, l_m⟩_A of length m → a path subregister read by a map out from the algorithm basis states, with all paths of length ≤ m; reason: Σ_{x_path}|x_path⟩⟨x_path|_A ⊗ Π is Σ_a |a⟩⟨a| ⊗ Π_{out a}; basis states without a candidate path contribute 0 as in (30), (31)
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 3.6 (Fundamental lemma for cpWT), p. 18

import Mathlib
import Definitions.hex_46.hex_9e.Def_WeldedTreeHard_Paths

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 3.6** (Fundamental lemma for cpWT; Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 3.6, p. 18). For
any state after `q` queries with `q + m ≤ √N/8`,
`‖Π^{wt}_{AI} |ψ^{(cpWT)}_{A,q}⟩‖ ≤ ‖Π^{cpWT}_{AI} |ψ^{(cpWT)}_{A,q}⟩‖ + O(m/N^{1/4})`.

**Formalization Note.** `O(·)` is one absolute constant chosen first. The algorithm register holds an
output path subregister read by `out` (the candidate path in the basis state `a` is `out a`), whose paths
have length at most `m`; `Π^{cpWT}_{AI}`, `Π^{wt}_{AI}` are (30), (31) (`jointVerif` with `projPathCp`,
`projPathWt`). `q ≥ 1`, `n` even, any valid welded tree, `l = n/2`. -/
theorem lemma_3_6 :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Even n →
      ∀ G : WeldedInstance n, G.IsValid →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (q m : ℕ), 1 ≤ q →
        (q : ℝ) + m ≤ Real.sqrt (2 ^ n) / 8 →
      ∀ (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (out : QReg n × W → List (Fin 3 × ℕ)),
        (∀ a, (out a).length ≤ m) →
        ‖jointVerif (n / 2) G out (projPathWt (n / 2) G) (psiCpWT (n / 2) G A)‖ ≤
          ‖jointVerif (n / 2) G out (projPathCp (n / 2) G) (psiCpWT (n / 2) G A)‖ +
            C * m / (2 ^ n : ℝ) ^ ((1 : ℝ) / 4) := by sorry

end WeldedTreeHard
