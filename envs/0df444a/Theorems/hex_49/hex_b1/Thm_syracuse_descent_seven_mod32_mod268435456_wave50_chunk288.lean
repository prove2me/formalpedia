-- Prove2me | Theorems.hex_49.hex_b1.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk288
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk288
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:50.891856+00:00
-- url     : https://prove2.me/theorems/49b1cec3-c6e4-5bdb-af63-11f06ab593cc
-- title:
--   Syracuse 15-step descent, wave 50 chunk 288 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 288 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f3.hex_ce.Def_syracuseSevenMod32New32Step18Wave50Chunk288Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk288 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk288Classes) :
    syracuseStep^[19] n < n := by sorry
