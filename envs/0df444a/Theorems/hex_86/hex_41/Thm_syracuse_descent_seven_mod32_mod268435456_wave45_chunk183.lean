-- Prove2me | Theorems.hex_86.hex_41.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk183
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk183
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:32.566963+00:00
-- url     : https://prove2.me/theorems/86410e46-a69e-52ce-bb3e-24ff2813dbdc
-- title:
--   Syracuse 15-step descent, wave 45 chunk 183 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 183 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b7.hex_1a.Def_syracuseSevenMod32New32Step18Wave45Chunk183Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk183 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk183Classes) :
    syracuseStep^[19] n < n := by sorry
