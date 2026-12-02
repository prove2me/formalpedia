-- Prove2me | Theorems.hex_cb.hex_61.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk263
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk263
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:51.159103+00:00
-- url     : https://prove2.me/theorems/cb61cadf-8119-534c-94dd-879b3c745681
-- title:
--   Syracuse 15-step descent, wave 33 chunk 263 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 263 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4d.hex_0e.Def_syracuseSevenMod32New30Step14Wave33Chunk263Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk263 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk263Classes) :
    syracuseStep^[15] n < n := by sorry
