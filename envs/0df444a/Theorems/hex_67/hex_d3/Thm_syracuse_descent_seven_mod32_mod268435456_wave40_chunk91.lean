-- Prove2me | Theorems.hex_67.hex_d3.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk91
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk91
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:45.29614+00:00
-- url     : https://prove2.me/theorems/67d32405-25d0-5e9d-856e-73dd7ec41f8d
-- title:
--   Syracuse 15-step descent, wave 40 chunk 91 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 91 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b2.hex_55.Def_syracuseSevenMod32New32Step18Wave40Chunk91Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk91 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk91Classes) :
    syracuseStep^[19] n < n := by sorry
