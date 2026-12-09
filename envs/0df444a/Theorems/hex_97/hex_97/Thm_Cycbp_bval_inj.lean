-- Prove2me | Theorems.hex_97.hex_97.Thm_Cycbp_bval_inj
-- name    : Cycbp.bval_inj
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:55:53.550456+00:00
-- url     : https://prove2.me/theorems/97974429-289d-58f7-830c-521fefbeef17
-- title:
--   Concatenated pairwise disjoint blocks list distinct integers
-- statement:
--   A *block* $b=(s,\varepsilon,\ell)$ (`Cycbp.Blk`) consists of an integer $s$, a direction $\varepsilon\in\{\text{up},\text{down}\}$ and a length $\ell\in\mathbb N$; its entries are $b(u)=s+u$ if it goes up and $b(u)=s-u$ if it goes down, for $u=0,\dots,\ell-1$, and its last entry is $\mathrm{last}(b)=b(\ell-1)$. It occupies the interval $[\mathrm{lo}(b),\mathrm{hi}(b)]$, where $\mathrm{lo}(b)=s,\ \mathrm{hi}(b)=s+\ell-1$ if it goes up and $\mathrm{lo}(b)=s-\ell+1,\ \mathrm{hi}(b)=s$ if it goes down. Two blocks $b,b'$ are *disjoint* if $\mathrm{hi}(b)<\mathrm{lo}(b')$ or $\mathrm{hi}(b')<\mathrm{lo}(b)$. For a list $B=(b_1,\dots,b_m)$ of blocks with lengths $\ell_1,\dots,\ell_m$, let $|B|=\ell_1+\dots+\ell_m$ (`Cycbp.btot`), let $B(t)$ (`Cycbp.bval`) be the entry in position $t$ (counted from $0$) of the concatenated sequence $b_1(0),\dots,b_1(\ell_1-1),b_2(0),\dots,b_m(\ell_m-1)$, and let $\mathrm{blast}(B)=\mathrm{last}(b_m)$ be the last entry of the last block.
--
--   Let $B$ be a list of blocks that are pairwise disjoint (every two blocks of the list, at different positions, are disjoint). Then for all positions $t_1,t_2<|B|$,
--   $$B(t_1)=B(t_2)\ \Longrightarrow\ t_1=t_2.$$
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

theorem bval_inj : ∀ (bs : List Blk), bs.Pairwise Disj → ∀ t₁ t₂, t₁ < btot bs → t₂ < btot bs →
    bval bs t₁ = bval bs t₂ → t₁ = t₂ := by sorry

end Cycbp
