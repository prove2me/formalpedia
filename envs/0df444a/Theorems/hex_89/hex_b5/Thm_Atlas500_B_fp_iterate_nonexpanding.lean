-- Prove2me | Theorems.hex_89.hex_b5.Thm_Atlas500_B_fp_iterate_nonexpanding
-- name    : Atlas500.B.fp_iterate_nonexpanding
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:32:30.080116+00:00
-- url     : https://prove2.me/theorems/89b5fcd9-010d-5ba8-9a53-d4291bbfc682
-- title:
--   Iterating a non-expanding stack-computable step is polynomial time
-- statement:
--   Let $F$ be a word function computed by a bit-stack program within a polynomial clock (`StackFP F`) which never lengthens its argument: $|F(v)| \le |v|$ for every $v$. Read an input $u$ as a unary repetition count $m$ — the length of its leading block of ones — followed, after the first zero, by a payload $v$. Then $u \mapsto F^{m}(v)$ is computable in polynomial time by a multi-tape Atlas machine (`FP`).
--
--   This is the hypothesis-free form of bounded iteration: for a non-expanding step function the orbit can never leave the input's own length, so no separate growth bound has to be supplied. Sorting passes, parsing passes, erasure and reduction steps, and counters that count down are all of this kind.
-- source:
--   Derived statement, proved here. The iteration is built in the bit-stack model of Def_AtlasBitStacks and transported to the Atlas multi-tape model of Atlas500/GroupB/Models.lean, whose output stream is write-only; cf. C. Papadimitriou, Computational Complexity, 1994, Sections 2.3 and 2.5.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
import Definitions.hex_35.hex_7c.Def_AtlasBitStacks
open Atlas500.B AtlasBitStacks

theorem Atlas500.B.fp_iterate_nonexpanding (F : Word → Word) (hF : StackFP F)
    (hmono : ∀ v, (F v).length ≤ v.length) :
    FP (fun u => F^[(u.takeWhile id).length] (u.drop ((u.takeWhile id).length + 1))) := by
  sorry
