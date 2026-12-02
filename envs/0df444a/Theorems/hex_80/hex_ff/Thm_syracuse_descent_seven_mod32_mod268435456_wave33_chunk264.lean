-- Prove2me | Theorems.hex_80.hex_ff.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk264
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk264
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:51.563284+00:00
-- url     : https://prove2.me/theorems/80ffde77-4329-56fd-9f1d-203347b99e87
-- title:
--   Syracuse 15-step descent, wave 33 chunk 264 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 264 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4f.hex_b4.Def_syracuseSevenMod32New30Step14Wave33Chunk264Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk264 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk264Classes) :
    syracuseStep^[15] n < n := by sorry
