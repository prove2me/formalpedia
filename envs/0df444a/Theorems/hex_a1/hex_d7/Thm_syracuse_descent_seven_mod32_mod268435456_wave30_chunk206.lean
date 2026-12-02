-- Prove2me | Theorems.hex_a1.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk206
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk206
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:23.388015+00:00
-- url     : https://prove2.me/theorems/a1d78e66-ecf3-5a36-a9d1-d26964a93a84
-- title:
--   Syracuse 15-step descent, wave 30 chunk 206 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 206 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_15.hex_db.Def_syracuseSevenMod32New30Step14Wave30Chunk206Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk206 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk206Classes) :
    syracuseStep^[15] n < n := by sorry
