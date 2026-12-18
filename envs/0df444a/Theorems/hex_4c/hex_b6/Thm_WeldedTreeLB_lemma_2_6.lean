-- Prove2me | Theorems.hex_4c.hex_b6.Thm_WeldedTreeLB_lemma_2_6
-- name    : WeldedTreeLB.lemma_2_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:03.377914+00:00
-- url     : https://prove2.me/theorems/4cb63dac-798b-5a91-8b29-cbd88d7c8a0b
-- title:
--   Lemma 2.6 — inverse sanitization: ‖ciO − ciO^db‖_{≤t} ≤ 4√(2N/(M − t))
-- statement:
--   For all $N<M$, every encoding of $[M]$ and every $0\le t<M$: $\|\mathrm{ciO}-\mathrm{ciO}^{db}\|_{\le t}=\|(\mathrm{ciO}-\mathrm{ciO}^{db})\Pi^{db}_{\le t}\|\le4\sqrt{2N/(M-t)}$, as operators on the query registers $(b,x,z)$ and the database. In particular, if $t\le M/2$ the norm is at most $8\sqrt{N/M}$.
--
--   Differences from the source:
--   - generalization: elements of [M] have "fixed distinct bit-string encodings" (p. 5) → the statement holds for every injective encoding enc : [M] ↪ {0,1}^k; reason: a fixed encoding is one instance of the quantifier
--   - reading: "in particular, the bound is O(√(N/M)) when t ≤ M/2" → the explicit bound 8√(N/M) when 2t ≤ M; reason: 4√(2N/(M − t)) ≤ 4√(4N/M) = 8√(N/M) for t ≤ M/2
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma 2.6, p. 9

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_80.hex_74.Def_WeldedTreeLB_Injective

namespace WeldedTreeLB

/-- **Lemma 2.6** (Inverse sanitization; arXiv:2609.26712v1, Lemma 2.6, p. 9, eq. (30)). For
`N < M` and `0 ≤ t < M`, `‖ciO − ciO^db‖_{≤t} = ‖(ciO − ciO^db) Π^db_{≤t}‖ ≤ 4√(2N/(M − t))`,
as operators on the query registers `(b, x, z)` and the database. In particular, when `t ≤ M/2`
the bound is at most `8√(N/M)`. -/
theorem lemma_2_6 (N M k t : ℕ) (enc : Fin M ↪ Bits k) (hNM : N < M) (ht : t < M) :
    normLe (ciO N enc - ciOdb N enc) t ≤ 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) ∧
    (2 * t ≤ M → normLe (ciO N enc - ciOdb N enc) t ≤ 8 * Real.sqrt ((N : ℝ) / M)) := by sorry

end WeldedTreeLB
