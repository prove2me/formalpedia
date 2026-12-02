-- Prove2me | Theorems.hex_51.hex_b2.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1420
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1420
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:57.685058+00:00
-- url     : https://prove2.me/theorems/51b2220c-deda-5f78-ae6e-02712da806cd
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1420 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1420 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ff.hex_42.Def_syracuseSevenMod32New32Step18Wave106Chunk1420Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1420 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1420Classes) :
    syracuseStep^[19] n < n := by sorry
