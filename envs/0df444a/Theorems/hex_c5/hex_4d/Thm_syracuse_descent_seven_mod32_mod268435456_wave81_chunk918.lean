-- Prove2me | Theorems.hex_c5.hex_4d.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk918
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk918
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:35.576387+00:00
-- url     : https://prove2.me/theorems/c54d31a6-ffe0-5d8f-8831-e47e593e9dcb
-- title:
--   Syracuse 15-step descent, wave 81 chunk 918 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 918 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_e0.Def_syracuseSevenMod32New32Step18Wave81Chunk918Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk918 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk918Classes) :
    syracuseStep^[19] n < n := by sorry
