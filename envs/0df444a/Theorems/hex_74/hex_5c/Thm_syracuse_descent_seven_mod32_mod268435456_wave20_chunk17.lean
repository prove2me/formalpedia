-- Prove2me | Theorems.hex_74.hex_5c.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk17
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk17
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:51.095699+00:00
-- url     : https://prove2.me/theorems/745c990b-732e-5139-8ac9-c473298b3ea0
-- title:
--   Syracuse 15-step descent, wave 20 chunk 17 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 17 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ae.hex_c3.Def_syracuseSevenMod32New30Step14Wave20Chunk17Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk17 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk17Classes) :
    syracuseStep^[15] n < n := by sorry
