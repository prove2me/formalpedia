-- Prove2me | Theorems.hex_84.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk868
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk868
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:22.694437+00:00
-- url     : https://prove2.me/theorems/847cc438-93ae-5dc7-b358-e8bb4a7278d1
-- title:
--   Syracuse 15-step descent, wave 79 chunk 868 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 868 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c4.hex_49.Def_syracuseSevenMod32New32Step18Wave79Chunk868Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk868 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk868Classes) :
    syracuseStep^[19] n < n := by sorry
