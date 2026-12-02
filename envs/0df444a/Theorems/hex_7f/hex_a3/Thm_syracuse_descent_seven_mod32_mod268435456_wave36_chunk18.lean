-- Prove2me | Theorems.hex_7f.hex_a3.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk18
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk18
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:37.001535+00:00
-- url     : https://prove2.me/theorems/7fa310f0-cdb9-555e-98da-6d110fbb26ef
-- title:
--   Syracuse 15-step descent, wave 36 chunk 18 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 18 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5b.hex_bf.Def_syracuseSevenMod32New32Step18Wave36Chunk18Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk18 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk18Classes) :
    syracuseStep^[19] n < n := by sorry
