-- Prove2me | Theorems.hex_64.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk217
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk217
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:24.460051+00:00
-- url     : https://prove2.me/theorems/647c9cb6-bdf2-5533-8897-c0c041929a48
-- title:
--   Syracuse 15-step descent, wave 30 chunk 217 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 217 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_74.hex_30.Def_syracuseSevenMod32New30Step14Wave30Chunk217Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk217 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk217Classes) :
    syracuseStep^[15] n < n := by sorry
