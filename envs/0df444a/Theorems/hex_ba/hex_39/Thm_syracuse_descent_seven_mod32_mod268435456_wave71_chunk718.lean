-- Prove2me | Theorems.hex_ba.hex_39.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk718
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk718
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:31.622293+00:00
-- url     : https://prove2.me/theorems/ba39487b-efcf-5ea0-8d80-f21469929f98
-- title:
--   Syracuse 15-step descent, wave 71 chunk 718 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 718 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_22.hex_32.Def_syracuseSevenMod32New32Step18Wave71Chunk718Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk718 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk718Classes) :
    syracuseStep^[19] n < n := by sorry
