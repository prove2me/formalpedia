-- Prove2me | Theorems.hex_57.hex_01.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk60
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk60
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:55.808227+00:00
-- url     : https://prove2.me/theorems/5701bb03-eff9-58a5-a54b-b674d9b7d4c6
-- title:
--   Syracuse 15-step descent, wave 22 chunk 60 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 60 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_45.hex_c3.Def_syracuseSevenMod32New30Step14Wave22Chunk60Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk60 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk60Classes) :
    syracuseStep^[15] n < n := by sorry
