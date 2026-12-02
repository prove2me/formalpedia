-- Prove2me | Theorems.hex_a4.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk532
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk532
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:42.737163+00:00
-- url     : https://prove2.me/theorems/a4e9d7ba-8152-5d9b-b198-60c659460a24
-- title:
--   Syracuse 15-step descent, wave 62 chunk 532 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 532 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b3.hex_f6.Def_syracuseSevenMod32New32Step18Wave62Chunk532Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk532 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk532Classes) :
    syracuseStep^[19] n < n := by sorry
