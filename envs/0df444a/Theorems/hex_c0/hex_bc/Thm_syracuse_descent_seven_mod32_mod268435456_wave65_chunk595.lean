-- Prove2me | Theorems.hex_c0.hex_bc.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk595
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk595
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:22.042284+00:00
-- url     : https://prove2.me/theorems/c0bcdb6f-6909-5b84-bb8f-18e4fd4a1e9a
-- title:
--   Syracuse 15-step descent, wave 65 chunk 595 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 595 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0b.hex_97.Def_syracuseSevenMod32New32Step18Wave65Chunk595Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk595 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk595Classes) :
    syracuseStep^[19] n < n := by sorry
