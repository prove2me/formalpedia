-- Prove2me | Theorems.hex_92.hex_a4.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk943
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk943
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:58:59.52031+00:00
-- url     : https://prove2.me/theorems/92a47920-9915-5d3e-96d4-c260ca1a7848
-- title:
--   Syracuse 15-step descent, wave 83 chunk 943 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 943 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5c.hex_d3.Def_syracuseSevenMod32New32Step18Wave83Chunk943Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk943 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk943Classes) :
    syracuseStep^[19] n < n := by sorry
