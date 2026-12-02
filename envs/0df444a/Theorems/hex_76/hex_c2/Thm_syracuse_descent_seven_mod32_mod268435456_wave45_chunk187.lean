-- Prove2me | Theorems.hex_76.hex_c2.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk187
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk187
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:33.262019+00:00
-- url     : https://prove2.me/theorems/76c2f002-5d51-5ff8-89b2-2cbaee313900
-- title:
--   Syracuse 15-step descent, wave 45 chunk 187 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 187 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_67.hex_33.Def_syracuseSevenMod32New32Step18Wave45Chunk187Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk187 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk187Classes) :
    syracuseStep^[19] n < n := by sorry
