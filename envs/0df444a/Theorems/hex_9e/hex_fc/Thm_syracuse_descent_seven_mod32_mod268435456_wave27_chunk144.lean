-- Prove2me | Theorems.hex_9e.hex_fc.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk144
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk144
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:36.250487+00:00
-- url     : https://prove2.me/theorems/9efcfe19-477e-5cbe-bb87-d80a3d027639
-- title:
--   Syracuse 15-step descent, wave 27 chunk 144 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 144 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f1.hex_ee.Def_syracuseSevenMod32New30Step14Wave27Chunk144Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk144 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk144Classes) :
    syracuseStep^[15] n < n := by sorry
