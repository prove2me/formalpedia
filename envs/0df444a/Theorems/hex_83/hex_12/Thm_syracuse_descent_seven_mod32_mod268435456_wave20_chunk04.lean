-- Prove2me | Theorems.hex_83.hex_12.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk04
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk04
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:49.023959+00:00
-- url     : https://prove2.me/theorems/8312b302-d6e4-518e-97a3-5996a751fdeb
-- title:
--   Syracuse 15-step descent, wave 20 chunk 4 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 4 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_29.hex_c5.Def_syracuseSevenMod32New30Step14Wave20Chunk04Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk04 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk04Classes) :
    syracuseStep^[15] n < n := by sorry
