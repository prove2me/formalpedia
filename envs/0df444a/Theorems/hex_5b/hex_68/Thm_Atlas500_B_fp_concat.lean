-- Prove2me | Theorems.hex_5b.hex_68.Thm_Atlas500_B_fp_concat
-- name    : Atlas500.B.fp_concat
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:17:33.547688+00:00
-- url     : https://prove2.me/theorems/5b68918b-c356-5aa3-bf0c-6fd2b0d3b3d4
-- title:
--   Polynomial time is closed under concatenation of outputs
-- statement:
--   Atlas machines print to a write-only output stream: the output bits of a computation are appended to `revOutput` and can never be read back, by that machine or any other. As a result, none of the usual closure properties of polynomial-time computation are available in this model, and a reduction cannot post-process the answer of a machine it is given.
--
--   This statement is the closure property that survives the restriction. If `f` and `g` are both in `FP`, then so is the function
--   $$w \mapsto f(w) \mathbin{+\mkern-10mu+} g(w),$$
--   whose value is the output of the first machine followed by the output of the second. No machine ever needs to read the other's output: the two output streams are simply concatenated in order.
--
--   The construction is a single machine in three stages, over the alphabet $\max(s_f, s_g)$ and with $t_f + t_g + 2$ tapes:
--
--   1. a copier writes the input onto a spare tape and returns both heads to position $0$, in $2|w|+2$ steps;
--   2. the machine for $f$ runs on tape $0$ and prints $f(w)$;
--   3. the machine for $g$ runs with its own tape $0$ held at the spare copy, and prints $g(w)$.
--
--   Stage 2 may leave tape $0$ in any state whatsoever, which is why stage 3 reads the copy made in stage 1.
-- source:
--   Closure of polynomial time under sequential composition of outputs, in the Atlas multi-tape machine model of Atlas500/GroupB/Models.lean, where the output stream is write-only. Standard sequential-composition construction, cf. C. Papadimitriou, Computational Complexity, 1994, Section 2.3.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
open Atlas500.B

theorem Atlas500.B.fp_concat (f g : Word → Word) (hf : FP f) (hg : FP g) :
    FP (fun w => f w ++ g w) := by sorry
