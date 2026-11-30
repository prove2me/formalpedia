-- Prove2me | Theorems.hex_5a.hex_57.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_region_candidates
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.region_candidates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:12.188051+00:00
-- url     : https://prove2.me/theorems/5a57d7a8-8bf2-5ac7-a448-cb5b8bf000a0
-- title:
--   Solution regions decode to explicit candidate solutions (FGHS22 §4.1)
-- statement:
--   Let $I=(n,m,S,P,C)$ be an abstract instance of Either-Solution(End-of-Line, Iter), and write $K=16U$, $c=8U$ with $U=2^m$ for the side lengths of the FGHS22 construction (big squares $B(v,v)$ have side $K$; the PLS-labyrinth inside $B(v,v)$ starts at offset $c$ and its medium squares have side $4$).
--
--   Suppose the unit square $[X,X+1]\times[Y,Y+1]$, with $X,Y\in\mathbb Z$, lies in a *solution region* of the construction: in the big square $B(v,v)$ of a solution $v$ of the preprocessed End-of-Line instance, or in the medium square $M(u,u)$ of a solution $u$ of the preprocessed Iter instance inside a labyrinth of type LA, or in the corresponding medium square of a labyrinth of type LB (rotated by $180^\circ$). Then one of the three explicitly computable candidates is a solution:
--
--   1. $v=\lfloor X/K\rfloor+1$ is an End-of-Line solution $\mathrm{Sol}_V(v)$;
--   2. $u=\lfloor (Y-\lfloor X/K\rfloor K-c-2)/4\rfloor+1$ is an Iter solution $\mathrm{Sol}_{\mathrm{Iter}}(u)$;
--   3. $u=\lfloor (\lfloor X/K\rfloor K+K-c-3-Y)/4\rfloor+1$ is an Iter solution $\mathrm{Sol}_{\mathrm{Iter}}(u)$.
--
--   This is the decoding step of the reduction from Either-Solution(End-of-Line, Iter) to 2D-KKT in FGHS22 §4.1: a KKT point found in a solution region is mapped back, by floor divisions only, to a polynomial list of candidate vertices, one of which is guaranteed to be a solution of the original instance.
--
--   **Formalization Note** The three candidates are natural numbers obtained by `Int.toNat`; integer division is Lean's `Int` division, which equals the floor for positive divisors.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.1.5 (solution regions) and Section 4.1.6 (extracting solutions), pp.36-41

import Mathlib
import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem region_candidates (I : AbsInst) (X Y : ℤ) (h : I.CellInRegion X Y) :
    I.SolV (X / I.K + 1).toNat ∨
    I.SolIter ((Y - X / I.K * I.K - I.c - 2) / 4 + 1).toNat ∨
    I.SolIter ((X / I.K * I.K + I.K - I.c - 3 - Y) / 4 + 1).toNat := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
