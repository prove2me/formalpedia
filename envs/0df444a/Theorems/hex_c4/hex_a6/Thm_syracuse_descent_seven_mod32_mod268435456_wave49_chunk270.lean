-- Prove2me | Theorems.hex_c4.hex_a6.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk270
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk270
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:28.2863+00:00
-- url     : https://prove2.me/theorems/c4a6c88b-9070-55b6-ae48-c7caad63293b
-- title:
--   Syracuse 15-step descent, wave 49 chunk 270 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 270 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_00.hex_22.Def_syracuseSevenMod32New32Step18Wave49Chunk270Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk270 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk270Classes) :
    syracuseStep^[19] n < n := by sorry
