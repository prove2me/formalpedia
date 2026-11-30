-- Prove2me | Theorems.hex_d8.hex_58.Thm_SPGT_S16_crst_16_1_claim1
-- name    : SPGT.S16.crst_16_1_claim1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:05:27.363886+00:00
-- url     : https://prove2.me/theorems/d8582f0c-b720-540f-818f-54fb5ab6dcba
-- title:
--   CRST 16.1, claim (1): opposite-parity neighbours on a rim path
-- statement:
--   Let $G\in\mathcal F_6$ and let $(C,Y)$ be a wheel in $G$. Let $v\in V(G)\setminus(V(C)\cup Y)$ be a vertex that is not $Y$-complete. Let $P$ be a path of $C$ of length at least $1$ whose two ends are adjacent to $v$ and have opposite wheel-parity with respect to $(C,Y)$. Then either some internal vertex of $P$ is adjacent to $v$, or $P$ has length $1$.
--
--   This is statement (1) in the proof of CRST 16.1. It is the key step from which both assertions of 16.1 follow.
--
--   **Formalization Note.** The rim is a cyclically listed hole `cl`. The path $P$ is the arc `cl[a], cl[a+1], …, cl[a+d]` (indices modulo $|C|$), and $1\le d\le |C|-2$, so that it is an induced path of $C$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, §16, pp. 166-167, Theorem 16.1, claim (1) in the proof, p. 167

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel

open StrongPerfectGraph.Main SPGT

namespace SPGT.S16

theorem crst_16_1_claim1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y) (v : V) (hvC : v ∉ cl)
    (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y) (a d : ℕ) (hd1 : 1 ≤ d) (hd : d + 2 ≤ cl.length)
    (u w : V) (hu : cyc cl a 0 = some u) (hw : cyc cl a d = some w) (hvu : G.Adj v u)
    (hvw : G.Adj v w) (hopp : ¬ SameWheelParity G cl Y u w) :
    d = 1 ∨ ∃ t, 0 < t ∧ t < d ∧ ∃ x, cyc cl a t = some x ∧ G.Adj v x := by sorry

end SPGT.S16
