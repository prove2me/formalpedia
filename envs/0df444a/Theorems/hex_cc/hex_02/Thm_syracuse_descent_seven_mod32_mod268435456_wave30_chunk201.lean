-- Prove2me | Theorems.hex_cc.hex_02.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk201
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk201
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:22.673223+00:00
-- url     : https://prove2.me/theorems/cc028eb5-d959-50f7-bfdf-a122a650950b
-- title:
--   Syracuse 15-step descent, wave 30 chunk 201 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 201 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f3.hex_0e.Def_syracuseSevenMod32New30Step14Wave30Chunk201Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk201 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk201Classes) :
    syracuseStep^[15] n < n := by sorry
