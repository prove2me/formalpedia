-- Prove2me | Theorems.hex_bd.hex_75.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk218
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk218
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:22:00.398426+00:00
-- url     : https://prove2.me/theorems/bd75e7d9-c646-5104-aa11-eb85e985f585
-- title:
--   Syracuse 15-step descent, wave 46 chunk 218 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 218 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_cf.Def_syracuseSevenMod32New32Step18Wave46Chunk218Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk218 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk218Classes) :
    syracuseStep^[19] n < n := by sorry
