-- Prove2me | Theorems.hex_89.hex_7e.Thm_WeldedTreeHard_theorem_5_1
-- name    : WeldedTreeHard.theorem_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:11.821176+00:00
-- url     : https://prove2.me/theorems/897e7309-e7d1-5166-b682-28516a0d2374
-- title:
--   Theorem 5.1 — S_∘|c, ν⟩ = |c + ν, −ν⟩ for every column c and direction ν with |H^ν_c| > 0
-- statement:
--   For every even $n$, welded tree with a proper coloring, $c\in[0,2n+1]$ and $\nu\in\{+,0,-\}$ with $|H^\nu_c|>0$: $S_\circ|c,\nu\rangle=|c+\nu,-\nu\rangle$, where $S_\circ=pC_{edg}\,pC^{for}_{lab}\,P\,SWAP\,P\,pC^{for}_{lab}\,pC_{edg}$.
--
--   Differences from the source:
--   - encoding: ν ∈ {+, 0, −} and c + ν → ν ∈ {1, 0, −1} ⊆ ℤ and the natural number (c + ν).toNat; reason: |H^ν_c| > 0 forces c + ν ∈ [0, 2n+1]
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Theorem 5.1, p. 47

import Mathlib
import Definitions.hex_6d.hex_fe.Def_WeldedTreeHard_Walk

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Theorem 5.1** (Miloschewsky–Podder, arXiv:2609.20651v1, Theorem 5.1, p. 47). For any `c ∈ [0, 2n + 1]` and
`ν ∈ {+, 0, −}` such that `|H^ν_c| > 0`, `S_∘ |c, ν⟩ = |c + ν, −ν⟩`.

**Formalization Note.** `ν ∈ {+, 0, −}` is `1, 0, −1`, and `c + ν` is the natural number `c + ν` (it lies in
`[0, 2n + 1]` when `|H^ν_c| > 0`); `|c, ν⟩` is the column-direction state of p. 46 and
`S_∘ = pC_edg · pC^{for}_lab · P · SWAP · P · pC^{for}_lab · pC_edg` (published compression operators at
`l = n/2`). `n` even, any valid welded tree. -/
theorem theorem_5_1 (n : ℕ) (hn : Even n) (G : WeldedInstance n) (hG : G.IsValid) (c : ℕ)
    (hc : c ≤ 2 * n + 1) (ν : ℤ) (hν : ν = 1 ∨ ν = 0 ∨ ν = -1)
    (hH : 0 < (halfEdges (n / 2) G c ν).card) :
    shiftCirc (n / 2) G (colState (n / 2) G c ν) = colState (n / 2) G ((c : ℤ) + ν).toNat (-ν) := by sorry

end WeldedTreeHard
