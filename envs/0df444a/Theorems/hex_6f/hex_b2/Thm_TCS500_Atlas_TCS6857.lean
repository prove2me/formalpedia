-- Prove2me | Theorems.hex_6f.hex_b2.Thm_TCS500_Atlas_TCS6857
-- name    : TCS500.Atlas.TCS6857
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:51.541475+00:00
-- url     : https://prove2.me/theorems/6fb2cf71-0f29-5570-8f4a-2fc64799fdb7
-- title:
--   Polynomial mixing of the self-avoiding-walk pivot chain (TCS-6857)
-- statement:
--   Do there exist constants $C>0$ and $a\in\mathbb N_{\ge1}$ such that
--
--   $$
--   t_{\mathrm{pivot}}(n)\le Cn^a\qquad\text{for every integer }n\ge1?
--   $$
--
--    The chain below acts on rooted $n$-step self-avoiding walks in the square lattice, uses the five specified pivot symmetries, and counts every attempted pivot including rejection. Mixing means total-variation distance at most $1/4$ from the uniform law, from every starting walk.
--
--   For an integer $n\ge1$, the finite state space $\Omega_n$ consists of sequences $\omega=(\omega_0,\ldots,\omega_n)$ in $\mathbb Z^2$ such that $\omega_0=(0,0)$, $\|\omega_{i+1}-\omega_i\|_1=1$ for $0\le i<n$, and $\omega_i\ne\omega_j$ whenever $i\ne j$. Here $\|(x,y)\|_1=|x|+|y|$. Walks are ordered, rooted at the origin and not identified under rotation, reflection or reversal. There is no confining box or additional energy weight. Let $\pi_n$ give equal probability $1/|\Omega_n|$ to each walk.
--
--   In one step independently choose $k$ uniformly from $\{0,\ldots,n\}$ and $S$ uniformly from these five maps:
--
--
--   $$
--   (x,y)\mapsto(y,-x),\quad(x,y)\mapsto(-x,-y),\quad(x,y)\mapsto(-y,x),\quad(x,y)\mapsto(x,-y),\quad(x,y)\mapsto(-x,y).
--   $$
--
--
--   These are the three nontrivial quarter-turn rotations and the two coordinate-axis reflections in Example B.5. Propose
--
--
--   $$
--   \omega'_i=\begin{cases}\omega_i&i\le k,\\\omega_k+S(\omega_i-\omega_k)&i>k.\end{cases}
--   $$
--
--
--   If the proposal belongs to $\Omega_n$, accept it; otherwise keep $\omega$. In either case the time increases by one. Fresh choices are independent at subsequent steps. In particular $k=n$ always leaves the walk unchanged. Denote this transition matrix by $P_n$.
--
--   The proposal maps occur with the same probabilities as their inverses, so the chain is reversible for $\pi_n$. The irreducibility established in the source, together with the positive holding probability, gives a unique stationary law and convergence to it. Write $t_{\mathrm{pivot}}(n)$ for the [worst-start total variation mixing time](https://vaclavrozhon.github.io/atlas/definitions.html#probability-distance) of $P_n$ at tolerance $1/4$, over every walk in $\Omega_n$.
--
--   The clock counts proposals rather than CPU operations or accepted pivots. Testing whether a proposed walk intersects itself is part of implementing a transition, but its computational cost is not multiplied into this mathematical mixing time. The textbook’s instruction to repeat after rejection is interpreted as proceeding to the next proposal with the old state retained, as explicitly specified in Clisby’s standard pivot dynamics. Discarding all rejected attempts from the clock would define a different chain and is not the convention here.
--
--   Prove in Lean that the worst-start mixing time of the specified pivot chain is bounded by one polynomial in the walk length, or prove that every such bound fails. Count rejected pivots as steps when establishing either result.
-- source:
--   TCS-6857, Polynomial mixing of the self-avoiding-walk pivot chain, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6857. David A. Levin; Yuval Peres; with contributions by Elizabeth L. Wilmer Markov Chains and Mixing Times, Second Edition, Appendix B, Example B.5, printed pages 384–386 (PDF pages 400–402): five lattice symmetries, irreducibility and the open convergence question. https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Games.lean (Atlas500.GroupC.TCS6857).

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

theorem TCS500.Atlas.TCS6857 :
    Atlas500.GroupC.TCS6857 := by sorry
