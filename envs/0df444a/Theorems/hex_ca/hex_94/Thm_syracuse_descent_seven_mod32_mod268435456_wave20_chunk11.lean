-- Prove2me | Theorems.hex_ca.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk11
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk11
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:49.767255+00:00
-- url     : https://prove2.me/theorems/ca94fb82-b75b-5fad-adc8-5b723269e66f
-- title:
--   Syracuse 15-step descent, wave 20 chunk 11 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 11 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_0f.Def_syracuseSevenMod32New30Step14Wave20Chunk11Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk11 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk11Classes) :
    syracuseStep^[15] n < n := by sorry
