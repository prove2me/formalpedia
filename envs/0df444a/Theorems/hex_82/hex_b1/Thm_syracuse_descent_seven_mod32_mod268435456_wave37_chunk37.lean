-- Prove2me | Theorems.hex_82.hex_b1.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk37
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk37
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:08.553297+00:00
-- url     : https://prove2.me/theorems/82b1e3b8-b300-5968-8a26-e42bcdab1b09
-- title:
--   Syracuse 15-step descent, wave 37 chunk 37 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 37 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d4.hex_89.Def_syracuseSevenMod32New32Step18Wave37Chunk37Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk37 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk37Classes) :
    syracuseStep^[19] n < n := by sorry
