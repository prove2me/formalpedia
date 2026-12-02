-- Prove2me | Theorems.hex_81.hex_76.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk157
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk157
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:37.150088+00:00
-- url     : https://prove2.me/theorems/81768813-b500-566a-ade9-1af35b77f05f
-- title:
--   Syracuse 15-step descent, wave 27 chunk 157 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 157 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9e.hex_e6.Def_syracuseSevenMod32New30Step14Wave27Chunk157Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk157 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk157Classes) :
    syracuseStep^[15] n < n := by sorry
