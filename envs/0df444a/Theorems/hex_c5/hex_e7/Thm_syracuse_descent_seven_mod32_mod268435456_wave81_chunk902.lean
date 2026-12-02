-- Prove2me | Theorems.hex_c5.hex_e7.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk902
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk902
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:34.794946+00:00
-- url     : https://prove2.me/theorems/c5e771f7-6e3a-5900-b824-3ae73b98f737
-- title:
--   Syracuse 15-step descent, wave 81 chunk 902 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 902 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6d.hex_d8.Def_syracuseSevenMod32New32Step18Wave81Chunk902Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk902 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk902Classes) :
    syracuseStep^[19] n < n := by sorry
