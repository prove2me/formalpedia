-- Prove2me | Theorems.hex_a6.hex_62.Thm_SPGT_S16_crst_16_1b
-- name    : SPGT.S16.crst_16_1b
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:05:24.630129+00:00
-- url     : https://prove2.me/theorems/a662dc65-ae08-55a4-bab2-9749206761ea
-- title:
--   CRST 16.1: attachments of a vertex to a wheel
-- statement:
--   Let $G\in\mathcal F_6$ and let $(C,Y)$ be a wheel in $G$: $C$ is a hole of length at least $6$ (the rim), $Y$ is a nonempty anticonnected set disjoint from $C$ (the hub), and $C$ has two disjoint $Y$-complete edges. Let $v\in V(G)\setminus(V(C)\cup Y)$ be a vertex that is not $Y$-complete, and suppose that $v$ has two neighbours in $C$ of opposite wheel-parity. Then:
--
--   1. for any two neighbours $u,w$ of $v$ in $C$ of opposite wheel-parity, every path of $C$ between $u$ and $w$ contains a $(Y\cup\{v\})$-complete edge;
--   2. moreover, one of the following holds:
--      - $v$ has exactly two neighbours in $C$, and they are adjacent and both $Y$-complete;
--      - there is a 3-vertex path $p_1$-$p_2$-$p_3$ of $C$ whose vertices are all $(Y\cup\{v\})$-complete, such that every other neighbour of $v$ in $C$ has the same wheel-parity as $p_1$;
--      - $(C,Y\cup\{v\})$ is a wheel.
--
--   This is the basic attachment lemma for odd wheels. It is used to show that a recalcitrant graph contains no odd wheel.
--
--   **Formalization Note.** The rim is a cyclically listed hole `cl`, and positions are read modulo $|C|$. A "path of $C$ from $u$ to $w$" is the forward arc from position `idxOf u` to position `idxOf w`. We require it to be a genuine (induced) path, i.e. its length is at most $|C|-2$. This replaces the earlier statement `SPGT.S16.crst_16_1`, which also quantified over the non-induced long arc between two adjacent vertices and is false for that reason. A counterexample is the hole $p_0\cdots p_5$ with $Y=\{y\}$, $y\sim p_0,p_1,p_3,p_4$, and $v\sim p_0,p_1$ only, taking $u=p_1$, $w=p_0$. The definitions `RimEdgeComplete`, `arcCount`, `SameWheelParity` and `IsWheel` come from `SPGT_S16_Wheel`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, §16, pp. 166-167, Theorem 16.1

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel

open StrongPerfectGraph.Main SPGT

namespace SPGT.S16

theorem crst_16_1b {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y) (v : V) (hvC : v ∉ cl)
    (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y)
    (hopp : ∃ u ∈ cl, ∃ w ∈ cl, G.Adj v u ∧ G.Adj v w ∧ ¬ SameWheelParity G cl Y u w) :
    (∀ u ∈ cl, ∀ w ∈ cl, G.Adj v u → G.Adj v w → ¬ SameWheelParity G cl Y u w →
      (cl.idxOf w + cl.length - cl.idxOf u) % cl.length + 2 ≤ cl.length →
      ∃ t, t < (cl.idxOf w + cl.length - cl.idxOf u) % cl.length ∧
        RimEdgeComplete G cl (insert v Y) (cl.idxOf u + t)) ∧
    ((∃ k, k < cl.length ∧ RimEdgeComplete G cl Y k ∧
        ∀ u ∈ cl, (G.Adj v u ↔ (cyc cl k 0 = some u ∨ cyc cl k 1 = some u))) ∨
     (∃ k, k < cl.length ∧ RimEdgeComplete G cl (insert v Y) k ∧
        RimEdgeComplete G cl (insert v Y) (k + 1) ∧
        ∀ p1, cyc cl k 0 = some p1 → ∀ u ∈ cl, G.Adj v u →
          cyc cl k 0 ≠ some u → cyc cl k 1 ≠ some u → cyc cl k 2 ≠ some u →
          SameWheelParity G cl Y u p1) ∨
     IsWheel G cl (insert v Y)) := by sorry

end SPGT.S16
