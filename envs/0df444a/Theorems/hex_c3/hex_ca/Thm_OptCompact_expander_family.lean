-- Prove2me | Theorems.hex_c3.hex_ca.Thm_OptCompact_expander_family
-- name    : OptCompact.expander_family
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:14.001527+00:00
-- url     : https://prove2.me/theorems/c3ca07bb-1e0b-5019-bccc-a1016ac9dfb6
-- title:
--   Theorem 5.2: explicit bipartite expanders on $2^j+2^j$ vertices
-- statement:
--   For every $p\in\mathbb N$ and every power of two $N=2^j$ ($j\in\mathbb N$) there is a $d$-regular bipartite multigraph $G=(L,R,E)$ with $|L|=|R|=N$ and
--   $$d=2\cdot 8^{2^p},\qquad \varepsilon=\Bigl(\tfrac{89}{100}\Bigr)^{2^p},$$
--   such that for all $S\subseteq L$ and $T\subseteq R$
--   $$\Bigl|e(S,T)-\frac dN|S||T|\Bigr|\le\varepsilon\,d\sqrt{|S||T|},$$
--   where $e(S,T)$ counts the edges from $S$ to $T$ with multiplicity.
--
--   This is the explicit form of Theorem 5.2 of OptORAMa: for every target $\varepsilon>0$ a constant degree suffices (take $p$ with $0.89^{2^p}\le\varepsilon$). These graphs drive the swapping and matching steps of the compaction algorithms.
--
--   **Formalization Note** Multigraphs are allowed; $N=1,2,4,8$ and odd $j$ are included. The constant $0.89$ bounds the spectral gap $5\sqrt2/8$ of the Margulis–Gabber–Galil graph.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Theorem 5.2 and Appendix C.1

import Mathlib
import Definitions.hex_50.hex_15.Def_OptCompact

namespace OptCompact

/-- **Theorem 5.2 (bipartite expanders), explicit.** For every `p` and every power of two
`n = 2^j` there is a `d`-regular bipartite multigraph on `n + n` vertices, with
`d = 2 · 8^(2^p)`, satisfying the expander-mixing inequality with
`ε = (89/100)^(2^p)`:
`|e(S,T) - (d/n)|S||T|| ≤ ε d √(|S||T|)` for all `S, T`.
(The graphs come from the Margulis–Gabber–Galil graph, squared `p` times; `89/100` bounds its
spectral gap `5√2/8`.) -/
theorem expander_family (p j : ℕ) :
    ∃ G : BipGraph (2 ^ j) (2 * 8 ^ (2 ^ p)), G.Mixing ((89 / 100 : ℝ) ^ (2 ^ p)) := by
  sorry

end OptCompact
