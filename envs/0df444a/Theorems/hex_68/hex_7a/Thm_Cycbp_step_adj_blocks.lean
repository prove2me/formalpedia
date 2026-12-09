-- Prove2me | Theorems.hex_68.hex_7a.Thm_Cycbp_step_adj_blocks
-- name    : Cycbp.step_adj_blocks
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:56:35.182795+00:00
-- url     : https://prove2.me/theorems/687a55bc-f134-5515-9344-dc5c21995032
-- title:
--   Certificates from blocks: a block Hamiltonian path joins its ends after one round
-- statement:
--   A *block* $b=(s,\varepsilon,\ell)$ (`Cycbp.Blk`) consists of an integer $s$, a direction $\varepsilon\in\{\text{up},\text{down}\}$ and a length $\ell\in\mathbb N$; its entries are $b(u)=s+u$ if it goes up and $b(u)=s-u$ if it goes down, for $u=0,\dots,\ell-1$, and its last entry is $\mathrm{last}(b)=b(\ell-1)$. It occupies the interval $[\mathrm{lo}(b),\mathrm{hi}(b)]$, where $\mathrm{lo}(b)=s,\ \mathrm{hi}(b)=s+\ell-1$ if it goes up and $\mathrm{lo}(b)=s-\ell+1,\ \mathrm{hi}(b)=s$ if it goes down. Two blocks $b,b'$ are *disjoint* if $\mathrm{hi}(b)<\mathrm{lo}(b')$ or $\mathrm{hi}(b')<\mathrm{lo}(b)$. For a list $B=(b_1,\dots,b_m)$ of blocks with lengths $\ell_1,\dots,\ell_m$, let $|B|=\ell_1+\dots+\ell_m$ (`Cycbp.btot`), let $B(t)$ (`Cycbp.bval`) be the entry in position $t$ (counted from $0$) of the concatenated sequence $b_1(0),\dots,b_1(\ell_1-1),b_2(0),\dots,b_m(\ell_m-1)$, and let $\mathrm{blast}(B)=\mathrm{last}(b_m)$ be the last entry of the last block.
--
--   Let $k\ge2$, and for an integer $x$ write $c_x$ for the vertex $x\bmod k$ of $\{0,\dots,k-1\}$. Let $G$ be a graph on $\{0,\dots,k-1\}$ with $c_xc_{x+1}\in E(G)$ for every integer $x$. Let $B=(b_1,\dots,b_m)$, $m\ge1$, be a list of blocks and $\mathrm{lo}$ an integer such that:
--   1. every block has length at least $1$, and $|B|=k$;
--   2. every block lies in the window $[\mathrm{lo},\mathrm{lo}+k-1]$, i.e. $\mathrm{lo}\le\mathrm{lo}(b_a)$ and $\mathrm{hi}(b_a)<\mathrm{lo}+k$;
--   3. the blocks are pairwise disjoint;
--   4. every jump is an edge: $c_{\mathrm{last}(b_a)}c_{s(b_{a+1})}\in E(G)$ for $1\le a<m$, where $s(b)$ is the first entry of $b$.
--
--   Then, writing $G'$ for the graph after one round of the $C_k$-bootstrap process (which adds every pair $uv$, $u\ne v$, joined in $G$ by a path on exactly $k$ vertices),
--   $$c_{s(b_1)}\,c_{\mathrm{blast}(B)}\in E(G').$$
--
--   Block lists encode *certificates*: runs of consecutive cycle vertices joined by jumps, which, when they form a Hamiltonian path of the current graph, show that its two ends are joined in the next round of the $C_k$-process. This is the basic tool for producing new edges in the analysis of the graph $J(k,j)$ (a $k$-cycle with one chord), which leads to the chord theorem, a support result in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

namespace Blk

end Blk

section Path

variable {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin k)}

theorem step_adj_blocks (hk2 : 2 ≤ k) (hcyc : ∀ x, G.Adj (cv hk x) (cv hk (x + 1)))
    (b : Blk) (bs : List Blk) (lo : ℤ)
    (hlen : ∀ c ∈ b :: bs, 1 ≤ c.len) (htot : btot (b :: bs) = k)
    (hwin : ∀ c ∈ b :: bs, lo ≤ c.lo ∧ c.hi < lo + k)
    (hdisj : (b :: bs).Pairwise Disj)
    (hjump : (b :: bs).IsChain (fun c c' => G.Adj (cv hk c.last) (cv hk c'.s))) :
    (step k G).Adj (cv hk b.s) (cv hk (blast (b :: bs))) := by sorry

end Path

end Cycbp
