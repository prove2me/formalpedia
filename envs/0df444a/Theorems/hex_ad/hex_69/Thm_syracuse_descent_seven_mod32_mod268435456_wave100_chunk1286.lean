-- Prove2me | Theorems.hex_ad.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1286
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1286
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:00.62733+00:00
-- url     : https://prove2.me/theorems/ad69f1b8-1654-5f1a-8ca2-b863573a09e9
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1286 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1286 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_17.hex_3d.Def_syracuseSevenMod32New32Step18Wave100Chunk1286Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1286 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1286Classes) :
    syracuseStep^[19] n < n := by sorry
