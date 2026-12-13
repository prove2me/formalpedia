-- Prove2me | Theorems.hex_4a.hex_10.Thm_CongruencyTURam_M01P_step_correct
-- name    : CongruencyTURam.M01P.step_correct
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T13:29:39.697882+00:00
-- url     : https://prove2.me/theorems/4a10314f-85b4-5612-9701-d86e30ed930c
-- title:
--   Integer RAM outer step of the Lemma 7 algorithm: one direction and its multiplicity
-- statement:
--   **Setting.** The integer RAM of `CongruencyTU_Machine` acts on a register file $r:\mathbb N\to\mathbb Z$; programs are statements of the structured language `Stmt` of `CongruencyTU_RamToolkit`. For an invariant $\mathrm{Inv}$, a statement $S$, a register file $r$, a postcondition $P$ and a budget $c$, $\mathrm{Runs}(\mathrm{Inv},S,r,P,c)$ means that $S$ started in $r$ terminates in a register file $r'$ with $P(r')$ after at most $c$ executed instructions, and every intermediate register file satisfies $\mathrm{Inv}$. Throughout, $\mathrm{Inv}=\mathrm{Fits}(B_b)$: every register is smaller than $2^{B_b}$ in absolute value.
--
--   An environment $E$ supplies the value bound $V$ and the bit bound $B_b$. A layout $L$ supplies $k$, $n$, $m=k+n$ and disjoint memory regions with bases $b_M,b_N,b_R,b_W,b_V,b_A,b_{Row},b_{Col},b_{Out}$, all below $\mathrm{top}$. $\mathrm{Consts}(L,r)$ says that registers $2,\dots,24$ and $47$ hold the layout constants (for example $r(11)=n$, $r(13)=n-1$, $r(14)=m-1$). $\mathrm{Bounded}(V,r)$ means $|r(x)|\le V$ for every $x$. $\mathrm{TabAt}(r,b,n,m,X)$ means $r(b+hn+l)=X_{h,l}$ for $h<m$, $l<n$ (row-major storage). $\mathrm{VecAt}(r,b,\ell,u)$ means $r(b+i)=u_i$ for $i<\ell$, and $\mathrm{InReg}(x,b,\ell)$ means $b\le x<b+\ell$.
--
--   Let $s$ be a state of the reference algorithm (tableau $X$ and residual $r_s$), $t<n$, and $E,L$ with $\mathrm{top}\le V$. Suppose both $s$ and its successor $\mathrm{ostep}(s)$ satisfy the reference trace bounds $\mathrm{Regular}$, the register file $r$ represents $s$ ($\mathrm{Present}(E,L,s,r)$: bounded, layout constants, tableau at $b_M$, residual at $b_R$), and $r(27)=t$.
--
--   Then `outerStep` terminates within $1000(m+1)(n+1)^2$ instructions in a register file $q$ such that $q$ represents $\mathrm{ostep}(s)$, $q(27)=t$, the output row $t$ (cells $b_{Out}+tn,\dots,b_{Out}+tn+n-1$) holds the direction vector of $\mathrm{stepF}(s)$, the cell $b_{Out}+n^2+t$ holds its multiplicity, and the earlier outputs (cells $b_{Out}+j$ for $j<tn$ and $b_{Out}+n^2+j$ for $j<t$) are unchanged.
--
--   This is one of the correctness lemmas for the integer RAM implementation of the Lemma 7 reference algorithm; together they prove `CongruencyTU.lemma_7_ram`.
-- source:
--   Auxiliary RAM-verification lemma for the formalization of Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3, Lemma 7 (p. 5). Original to this Lean development: it states the correctness of one part of the integer RAM program that implements the reference algorithm `outF` of the published definition `CongruencyTU_Lemma7Flat`. Lean source: Lean/Ram/M01Step.lean, declaration `step_correct`.

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range
import Mathlib.Logic.Function.Iterate
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_8f.hex_c5.Def_CongruencyTU_Lemma7Flat
import Definitions.hex_9f.hex_46.Def_CongruencyTU_RamToolkit
import Definitions.hex_0f.hex_1e.Def_CongruencyTU_M01RamProgram
import Definitions.hex_60.hex_13.Def_CongruencyTU_M01RamSpecs

open CongruencyTU CongruencyTURam CongruencyTURam.M01F CongruencyTURam.M01P

theorem CongruencyTURam.M01P.step_correct : StepSpec := by sorry
