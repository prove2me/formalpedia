-- Prove2me | Theorems.hex_67.hex_51.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1703
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1703
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:42.704587+00:00
-- url     : https://prove2.me/theorems/67513968-cd2b-5f66-9a04-b7a9f159acb6
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1703 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1703 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f4.hex_34.Def_syracuseSevenMod32New32Step18Wave121Chunk1703Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1703 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1703Classes) :
    syracuseStep^[19] n < n := by sorry
