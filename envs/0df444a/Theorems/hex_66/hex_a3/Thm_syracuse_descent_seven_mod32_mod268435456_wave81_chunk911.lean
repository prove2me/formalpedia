-- Prove2me | Theorems.hex_66.hex_a3.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk911
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk911
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:35.425192+00:00
-- url     : https://prove2.me/theorems/66a3f826-e987-53ad-a92d-6727d2b6be7e
-- title:
--   Syracuse 15-step descent, wave 81 chunk 911 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 911 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e9.hex_05.Def_syracuseSevenMod32New32Step18Wave81Chunk911Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk911 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk911Classes) :
    syracuseStep^[19] n < n := by sorry
