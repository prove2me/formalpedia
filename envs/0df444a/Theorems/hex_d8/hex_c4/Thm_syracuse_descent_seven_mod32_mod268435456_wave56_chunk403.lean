-- Prove2me | Theorems.hex_d8.hex_c4.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk403
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk403
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:39.219945+00:00
-- url     : https://prove2.me/theorems/d8c43567-7cae-596c-a568-62cc56633f60
-- title:
--   Syracuse 15-step descent, wave 56 chunk 403 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 403 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_52.hex_d3.Def_syracuseSevenMod32New32Step18Wave56Chunk403Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk403 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk403Classes) :
    syracuseStep^[19] n < n := by sorry
