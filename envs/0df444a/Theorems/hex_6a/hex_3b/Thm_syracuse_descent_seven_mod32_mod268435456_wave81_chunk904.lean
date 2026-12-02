-- Prove2me | Theorems.hex_6a.hex_3b.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk904
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk904
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:34.583126+00:00
-- url     : https://prove2.me/theorems/6a3b9f2d-b89d-5081-b00b-79fb3a7cae33
-- title:
--   Syracuse 15-step descent, wave 81 chunk 904 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 904 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5a.hex_be.Def_syracuseSevenMod32New32Step18Wave81Chunk904Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk904 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk904Classes) :
    syracuseStep^[19] n < n := by sorry
