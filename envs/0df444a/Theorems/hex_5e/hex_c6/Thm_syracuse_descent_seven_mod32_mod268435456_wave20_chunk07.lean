-- Prove2me | Theorems.hex_5e.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk07
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk07
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:49.519767+00:00
-- url     : https://prove2.me/theorems/5ec6b3b5-f2de-5045-98a6-b5897551bd68
-- title:
--   Syracuse 15-step descent, wave 20 chunk 7 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 7 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_df.hex_8c.Def_syracuseSevenMod32New30Step14Wave20Chunk07Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk07 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk07Classes) :
    syracuseStep^[15] n < n := by sorry
