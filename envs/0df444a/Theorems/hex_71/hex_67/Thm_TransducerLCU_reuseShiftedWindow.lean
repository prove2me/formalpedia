-- Prove2me | Theorems.hex_71.hex_67.Thm_TransducerLCU_reuseShiftedWindow
-- name    : TransducerLCU.reuseShiftedWindow
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-12T19:42:44.718621+00:00
-- url     : https://prove2.me/theorems/7167cce3-cd99-58af-b846-898e0bfdfb2d
-- title:
--   Cancellation identity for two shifted finite-reuse windows
-- statement:
--   Let $S$ be a transducer of $V$ with catalyst map $\Gamma$, private block $T$ and private-to-public block $E$. Write $P_N$ for its length-$N$ finite reuse block and $G_R(T)$ for the average of the first $R$ powers of $T$. For $R>0$ and $k\ge0$, the combination $(R+k)P_{R+k}/R-kP_k/R$ equals $V-ET^kG_R(T)\Gamma$. The formula includes the $k=0$ term, for which the coefficient multiplying $P_0$ is zero.
-- source:
--   https://arxiv.org/abs/2609.40073v1, Sec. 3.2, Eqs. (99)–(103).

import Mathlib
import Definitions.hex_e8.hex_a0.Def_TransducerLCU_FiniteReuse

open Matrix TransducerLCU

theorem TransducerLCU.reuseShiftedWindow {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (V : Matrix ι ι ℂ) (Γ : Matrix κ ι ℂ)
    (hS : IsTransducer S V Γ) (R k : ℕ) (hR : 0 < R) :
    (((R + k : ℕ) : ℂ) / (R : ℂ)) • reuseP S (R + k) -
        ((k : ℂ) / (R : ℂ)) • reuseP S k =
      V - eBlock S * (tBlock S ^ k * reuseG (tBlock S) R) * Γ := by sorry
