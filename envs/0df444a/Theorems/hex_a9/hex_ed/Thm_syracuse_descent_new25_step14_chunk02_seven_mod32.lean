-- Prove2me | Theorems.hex_a9.hex_ed.Thm_syracuse_descent_new25_step14_chunk02_seven_mod32
-- name    : syracuse_descent_new25_step14_chunk02_seven_mod32
-- status  : Proved
-- author  : @Sneed
-- created : 2026-10-01T09:17:43.030998+00:00
-- url     : https://prove2.me/theorems/a9ed06b2-40a2-4c44-9daa-b6ff4603b7c6
-- title:
--   Syracuse step-14 descent on chunk 2/5 at $2^{25}$
-- statement:
--   For any natural number whose residue modulo $2^{25}$ belongs to the named 678-element chunk, the accelerated Syracuse iterate $T^{14}(n)$ is strictly smaller than $n$. Every representative in this chunk has total stripped exponent $S=24$, with $S+1\le 25$ and $3^{14}<2^{24}$, so the fixed representative certificate transfers to the full residue class.
-- source:
--   Computational certificate child of the Prove2Me Collatz residual tree; uniformity theorem https://prove2.me/theorems/cd79de19-4613-42b0-afc9-48de75023e4a.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9e.hex_be.Def_syracuseSevenMod32New25Step14Chunk02Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_new25_step14_chunk02_seven_mod32 (n : ℕ)
    (h : n % 33554432 ∈ syracuseSevenMod32New25Step14Chunk02Classes) :
    syracuseStep^[14] n < n := by sorry
