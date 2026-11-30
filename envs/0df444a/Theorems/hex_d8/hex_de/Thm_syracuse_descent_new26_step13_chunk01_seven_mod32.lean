-- Prove2me | Theorems.hex_d8.hex_de.Thm_syracuse_descent_new26_step13_chunk01_seven_mod32
-- name    : syracuse_descent_new26_step13_chunk01_seven_mod32
-- status  : Proved
-- author  : @Sneed
-- created : 2026-10-01T11:41:38.172596+00:00
-- url     : https://prove2.me/theorems/d8ded1f5-48a8-4d9c-8087-4a9587c6aa5f
-- title:
--   Syracuse step-13 descent on chunk 1/2 at $2^{26}$
-- statement:
--   For any natural number whose residue modulo $2^{26}$ belongs to the named 785-element chunk, the accelerated Syracuse iterate $T^{13}(n)$ is strictly smaller than $n$. Every representative in this chunk has total stripped exponent $S=25$, with $S+1\le 26$ and $3^{13}<2^{25}$, so the fixed representative certificate transfers to the full residue class.
-- source:
--   Computational certificate child of the Prove2Me Collatz residual tree; uniformity theorem https://prove2.me/theorems/cd79de19-4613-42b0-afc9-48de75023e4a.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2c.hex_70.Def_syracuseSevenMod32New26Step13Chunk01Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_new26_step13_chunk01_seven_mod32 (n : ℕ)
    (h : n % 67108864 ∈ syracuseSevenMod32New26Step13Chunk01Classes) :
    syracuseStep^[13] n < n := by sorry
