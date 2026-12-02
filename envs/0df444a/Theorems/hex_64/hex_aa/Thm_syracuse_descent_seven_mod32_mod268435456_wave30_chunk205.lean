-- Prove2me | Theorems.hex_64.hex_aa.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk205
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk205
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:22.551746+00:00
-- url     : https://prove2.me/theorems/64aa66e8-eb7c-52e2-9680-50f28e58013a
-- title:
--   Syracuse 15-step descent, wave 30 chunk 205 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 205 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_05.hex_10.Def_syracuseSevenMod32New30Step14Wave30Chunk205Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk205 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk205Classes) :
    syracuseStep^[15] n < n := by sorry
