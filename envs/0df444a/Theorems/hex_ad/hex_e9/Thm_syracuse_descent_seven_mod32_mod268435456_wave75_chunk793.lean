-- Prove2me | Theorems.hex_ad.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave75_chunk793
-- name    : syracuse_descent_seven_mod32_mod268435456_wave75_chunk793
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:31:37.871236+00:00
-- url     : https://prove2.me/theorems/ade90a02-f0d3-5723-91d0-d7c21b8f1155
-- title:
--   Syracuse 15-step descent, wave 75 chunk 793 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 75 chunk 793 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ad.hex_9d.Def_syracuseSevenMod32New32Step18Wave75Chunk793Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave75_chunk793 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave75Chunk793Classes) :
    syracuseStep^[19] n < n := by sorry
