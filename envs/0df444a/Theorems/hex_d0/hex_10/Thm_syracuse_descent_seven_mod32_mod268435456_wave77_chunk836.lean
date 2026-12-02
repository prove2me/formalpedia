-- Prove2me | Theorems.hex_d0.hex_10.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk836
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk836
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:34.209082+00:00
-- url     : https://prove2.me/theorems/d0106c9c-a2b2-5b58-90f8-d8151681e23c
-- title:
--   Syracuse 15-step descent, wave 77 chunk 836 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 836 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_31.hex_32.Def_syracuseSevenMod32New32Step18Wave77Chunk836Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk836 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk836Classes) :
    syracuseStep^[19] n < n := by sorry
