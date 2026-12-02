-- Prove2me | Theorems.hex_c2.hex_66.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk460
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk460
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:39.158133+00:00
-- url     : https://prove2.me/theorems/c266057a-cee9-53cf-a7fd-1b50344ce486
-- title:
--   Syracuse 15-step descent, wave 58 chunk 460 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 460 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0a.hex_85.Def_syracuseSevenMod32New32Step18Wave58Chunk460Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk460 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk460Classes) :
    syracuseStep^[19] n < n := by sorry
