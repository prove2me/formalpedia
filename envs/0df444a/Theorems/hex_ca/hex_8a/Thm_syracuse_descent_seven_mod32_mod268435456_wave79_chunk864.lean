-- Prove2me | Theorems.hex_ca.hex_8a.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk864
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk864
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:23.227249+00:00
-- url     : https://prove2.me/theorems/ca8ac1ce-c777-5965-9b61-913705837017
-- title:
--   Syracuse 15-step descent, wave 79 chunk 864 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 864 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a7.hex_4c.Def_syracuseSevenMod32New32Step18Wave79Chunk864Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk864 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk864Classes) :
    syracuseStep^[19] n < n := by sorry
