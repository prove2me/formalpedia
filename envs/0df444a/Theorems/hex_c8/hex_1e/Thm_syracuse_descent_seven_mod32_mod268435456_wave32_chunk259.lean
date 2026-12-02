-- Prove2me | Theorems.hex_c8.hex_1e.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk259
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk259
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:57.193151+00:00
-- url     : https://prove2.me/theorems/c81edd7b-228d-5fab-b3ab-1533378c9795
-- title:
--   Syracuse 15-step descent, wave 32 chunk 259 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 259 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dc.hex_61.Def_syracuseSevenMod32New30Step14Wave32Chunk259Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk259 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk259Classes) :
    syracuseStep^[15] n < n := by sorry
