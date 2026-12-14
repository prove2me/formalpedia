-- Prove2me | Theorems.hex_ad.hex_c6.Thm_Atlas500_B_fp_comp
-- name    : Atlas500.B.fp_comp
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T17:49:45.169533+00:00
-- url     : https://prove2.me/theorems/adc67168-507b-5256-a13e-e498b0c87e97
-- title:
--   Polynomial time is closed under composition
-- statement:
--   In the Atlas machine model a machine's output is appended to `revOutput`, a stream that nothing can read — not another machine, not the machine itself. The textbook proof that polynomial time is closed under composition ("run `M_f`, hand its output to `M_g`") therefore has no counterpart here, and without closure under composition there are no reductions: a reduction is exactly a machine that uses what another machine returned.
--
--   This statement supplies the law. If `f` and `g` are in `FP`, so is `w ↦ g(f(w))`.
--
--   The construction never reads a stream. The machine for `f` is run with its printing *recorded*: each bit it would print is instead written on a spare tape as that bit's own symbol, and the head advances. Since `initial` lays an input word out as exactly such symbols at positions `0, 1, 2, …` with blanks elsewhere, the spare tape ends up holding `f(w)` in precisely the format an input tape has. Its head is then rewound to position `0`, and the machine for `g` is run with its own tape `0` placed on that tape: it cannot tell the difference between this and having been started on `f(w)`, so it prints `g(f(w))`, which is the composite's only output.
--
--   The clock is polynomial because `|f(w)|` is at most the number of steps `M_f` took: with `n_f ≤ B_f(|w|+1)^{k_f}`, the second machine's own bound `B_g(|f(w)|+1)^{k_g}` is at most `B_g(B_f+1)^{k_g}(|w|+1)^{k_f k_g}`.
-- source:
--   Closure of polynomial time under composition, in the Atlas multi-tape machine model of Atlas500/GroupB/Models.lean, where the output stream is write-only. Standard sequential-composition construction, cf. C. Papadimitriou, Computational Complexity, 1994, Section 2.3.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
open Atlas500.B

theorem Atlas500.B.fp_comp (f g : Word → Word) (hf : FP f) (hg : FP g) :
    FP (fun w => g (f w)) := by
  sorry
