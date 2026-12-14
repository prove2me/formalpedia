-- Prove2me | Theorems.hex_70.hex_e0.Thm_Atlas500_B_fp_le_indicator
-- name    : Atlas500.B.fp_le_indicator
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:49:02.125578+00:00
-- url     : https://prove2.me/theorems/70e00457-20cc-5008-a6e9-e2831e8e9b53
-- title:
--   A comparison of measured lengths, with no branch
-- statement:
--   Let $f$ and $g$ be polynomial-time word functions. Then the function sending $w$ to a single mark when $|f(w)| \le |g(w)|$, and to the empty word otherwise, is polynomial time.
--
--   This is a comparison test whose result is a *length*, which is what the model can act on: a machine in this model cannot read what it has printed, so a branch taken on a printed bit is not available, but a region whose length is $0$ or $1$ can be used to gate, pad, clip or multiply. The construction uses no branch at all. Truncated subtraction of measured lengths is already available, because dropping $|g(w)|$ cells from $f(w)$ leaves $|f(w)| - |g(w)|$ of them; and $1 - (|f(w)| - |g(w)|)$ is exactly the indicator, since the inner difference is $0$ precisely when $|f(w)| \le |g(w)|$.
--
--   With it, minimum, maximum, capped arithmetic and bounded search all become ordinary compositions, so a polynomial-time machine can compute a schedule of dimensions that depends on comparisons against its own input length.
-- source:
--   Derived statement, proved here in the Atlas multi-tape model of Atlas500/GroupB/Models.lean, whose output stream is write-only, over the binary-ISIS schedule of TCS7167_BinaryISIS; cf. M. Ajtai, Generating hard instances of lattice problems, STOC 1996, for the parameter schedule.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
open Atlas500.B

theorem Atlas500.B.fp_le_indicator (f h : Word → Word) (hf : FP f) (hh : FP h) :
    FP (fun w => unary (if (f w).length ≤ (h w).length then 1 else 0)) := by
  sorry
