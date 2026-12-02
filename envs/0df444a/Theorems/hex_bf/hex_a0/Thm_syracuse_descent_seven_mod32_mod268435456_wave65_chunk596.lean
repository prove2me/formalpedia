-- Prove2me | Theorems.hex_bf.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk596
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk596
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:21.953583+00:00
-- url     : https://prove2.me/theorems/bfa0d5c9-30da-5b6f-86a1-32b083738fb3
-- title:
--   Syracuse 15-step descent, wave 65 chunk 596 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 596 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_0b.Def_syracuseSevenMod32New32Step18Wave65Chunk596Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk596 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk596Classes) :
    syracuseStep^[19] n < n := by sorry
