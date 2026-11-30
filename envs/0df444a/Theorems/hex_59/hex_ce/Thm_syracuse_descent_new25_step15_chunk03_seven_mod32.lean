-- Prove2me | Theorems.hex_59.hex_ce.Thm_syracuse_descent_new25_step15_chunk03_seven_mod32
-- name    : syracuse_descent_new25_step15_chunk03_seven_mod32
-- status  : Proved
-- author  : @Sneed
-- created : 2026-10-01T09:18:01.333618+00:00
-- url     : https://prove2.me/theorems/59cee38e-ac7c-480b-ac09-6bde67fff385
-- title:
--   Syracuse step-15 descent on chunk 3/13 at $2^{25}$
-- statement:
--   For any natural number whose residue modulo $2^{25}$ belongs to the named 746-element chunk, the accelerated Syracuse iterate $T^{15}(n)$ is strictly smaller than $n$. Every representative in this chunk has total stripped exponent $S=24$, with $S+1\le 25$ and $3^{15}<2^{24}$, so the fixed representative certificate transfers to the full residue class.
-- source:
--   Computational certificate child of the Prove2Me Collatz residual tree; uniformity theorem https://prove2.me/theorems/cd79de19-4613-42b0-afc9-48de75023e4a.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_32.hex_a6.Def_syracuseSevenMod32New25Step15Chunk03Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_new25_step15_chunk03_seven_mod32 (n : ℕ)
    (h : n % 33554432 ∈ syracuseSevenMod32New25Step15Chunk03Classes) :
    syracuseStep^[15] n < n := by sorry
