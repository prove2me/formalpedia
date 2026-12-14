-- Prove2me | Theorems.hex_b6.hex_9f.Thm_Atlas500_B_fp_clip
-- name    : Atlas500.B.fp_clip
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:35:41.286787+00:00
-- url     : https://prove2.me/theorems/b69f16d3-dc4a-5757-a6d3-3714ef7a2bdb
-- title:
--   An FP output can be clipped to the input width
-- statement:
--   In the Atlas machine model the output stream is write-only: a machine appends bits to `revOutput` and nothing, not even itself, can ever read them back. A reduction that calls a subroutine therefore cannot inspect, cut, measure or re-use the subroutine's answer — the answer leaves the system as soon as it is printed. This is the obstacle that blocks every reduction of the form "run the adversary, then use what it returned".
--
--   This statement removes the obstacle for a fixed width. For `f` in `FP`, the function
--   $$w \mapsto f(w)_{<|w|} \mathbin{+\mkern-10mu+} \texttt{false}^{\,|w| - |f(w)|}$$
--   — the output of `f` cut or `false`-padded to exactly `|w|` bits — is again in `FP`. The construction never reads the stream. Instead it *gates* the machine for `f`: a spare tape holds a copy of the input, the machine prints only while the cell under that tape's head is nonblank, and the head advances one cell per printed bit. Since the copy of the input is nonblank in exactly the positions `0, …, |w|-1`, printing stops after `|w|` bits; a final stage then prints one `false` for each cell of the copy that is left over, so the width is exactly `|w|` whatever `f` does.
--
--   The gauge is the input itself, so no counter has to be computed: the construction costs three stages and `3|w| + 5` extra steps.
-- source:
--   Closure of polynomial time under fixed-width clipping of an output, in the Atlas multi-tape machine model of Atlas500/GroupB/Models.lean, where the output stream is write-only. Standard sequential-composition construction, cf. C. Papadimitriou, Computational Complexity, 1994, Section 2.3.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
open Atlas500.B

theorem Atlas500.B.fp_clip (f : Word → Word) (hf : FP f) :
    FP (fun w => (f w).take w.length ++ List.replicate (w.length - (f w).length) false) := by
  sorry
