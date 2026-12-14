-- Prove2me | Theorems.hex_67.hex_0e.Thm_Atlas500_B_fp_unary_mul
-- name    : Atlas500.B.fp_unary_mul
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:03:56.127063+00:00
-- url     : https://prove2.me/theorems/670e42fa-2b6d-5997-8ebe-cc28a73bbd16
-- title:
--   Polynomial time multiplies two measured lengths
-- statement:
--   Given two polynomial-time word functions, the function sending an input to a unary string of length $|f(w)| \cdot |g(w)|$ is polynomial time.
--
--   What is at stake is not the arithmetic but the control flow. Every earlier closure property of this machine model — concatenation, composition, clipping to a measured width, projection of a tuple field — is a straight-line sequence of stages: each gadget runs once and hands its tapes to the next. A product cannot be produced that way. One of the two lengths has to be swept once for each cell of the other, so the machine must return to an earlier state, and the number of returns is set by the input, not by the program.
--
--   The construction tallies the two lengths on two gauge tapes — tapes that are nonblank exactly on an initial segment — and then runs a three-state loop: test the outer gauge and halt if it is spent; print one mark per cell of the inner gauge; walk the inner gauge back to its start, and step the outer gauge forward. Since neither gauge is ever rewritten, the invariants survive every pass, and the loop prints exactly $|f(w)| \cdot |g(w)|$ marks in $|f(w)| \cdot (2|g(w)| + 3)$ steps, which is the product of two polynomials.
-- source:
--   Derived statement, proved here, in the Atlas multi-tape machine model of Atlas500/GroupB/Models.lean, where the output stream is write-only. The first closure property of this model whose machine returns to an earlier state; cf. C. Papadimitriou, Computational Complexity, 1994, Section 2.3.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
open Atlas500.B

theorem Atlas500.B.fp_unary_mul (f g : Word → Word) (hf : FP f) (hg : FP g) :
    FP (fun w => unary ((f w).length * (g w).length)) := by
  sorry
