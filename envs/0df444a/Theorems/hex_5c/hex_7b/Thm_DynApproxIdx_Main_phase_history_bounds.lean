-- Prove2me | Theorems.hex_5c.hex_7b.Thm_DynApproxIdx_Main_phase_history_bounds
-- name    : DynApproxIdx.Main.phase_history_bounds
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T12:06:32.384272+00:00
-- url     : https://prove2.me/theorems/5c7be09e-b8b1-5ab6-abb3-452130d618c0
-- title:
--   The replay lifetime and scale bounds across two consecutive rebuilding phases
-- statement:
--   Let $N_i=\max(|T_i|,2^k)$ for $k\ge1$, and $q(s)=\lceil s/8\rceil$. A replay history starts at prefix $u$ with scale $s=N_u$; the next boundary is $v\in[u,u+q(s)]$. Assume the history consists of valid operations, begins with insertions through its first $s$ operations or its end, and has length at most $2s+q(s)+q(N_v)$. After these insertions, its size either equals $s$ during padding or equals $N_r$ for $u\le r\le v+q(N_v)$.
--
--   Then the history is an admissible $s$-restricted workload in the sense of Definition 3.3. In particular it has at most $4s$ operations and, after its initial insertions, its size stays in $[s/2,3s]$. For every external prefix $i$ in the two-phase window,
--   $$2^k\le s,\qquad 4N_i\le9s,\qquad s\le2N_i.$$
--   This supplies the deterministic lifetime and scale estimates for both copies of the index in Appendix A.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF 58–59), Length and history, lines 2270–2285, and Time and success probability, lines 2286–2288.

import Definitions.hex_a3.hex_46.Def_DynApproxIdx_Main_PhaseReplay

namespace DynApproxIdx.Main

theorem phase_history_bounds (k : ℕ) (hk : 1 ≤ k) (σ τ : List Op) (start pivot i : ℕ)
    (h : PhaseHistory k σ start pivot τ) (hstart : start ≤ i)
    (hend : i ≤ pivot + phaseLength (prefixSize k σ pivot)) :
    let s := prefixSize k σ start
    let n := prefixSize k σ i
    RestrictedSeq k s τ ∧ 2 ^ k ≤ s ∧ 4 * n ≤ 9 * s ∧ s ≤ 2 * n := by sorry

end DynApproxIdx.Main
