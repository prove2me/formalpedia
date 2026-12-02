-- Prove2me | Theorems.hex_9d.hex_48.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk224
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk224
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:04.789206+00:00
-- url     : https://prove2.me/theorems/9d48da16-c66d-5351-a8f5-7bbefa5bf34e
-- title:
--   Syracuse 15-step descent, wave 31 chunk 224 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 224 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_93.hex_f2.Def_syracuseSevenMod32New30Step14Wave31Chunk224Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk224 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk224Classes) :
    syracuseStep^[15] n < n := by sorry
