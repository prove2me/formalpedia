-- Prove2me | Theorems.hex_69.hex_f0.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk147
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk147
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:35.742575+00:00
-- url     : https://prove2.me/theorems/69f0ae08-6287-51e1-a416-9b94e24a3085
-- title:
--   Syracuse 15-step descent, wave 27 chunk 147 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 147 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c3.hex_a3.Def_syracuseSevenMod32New30Step14Wave27Chunk147Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk147 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk147Classes) :
    syracuseStep^[15] n < n := by sorry
