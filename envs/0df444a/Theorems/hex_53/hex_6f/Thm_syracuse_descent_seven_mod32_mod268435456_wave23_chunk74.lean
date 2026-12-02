-- Prove2me | Theorems.hex_53.hex_6f.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk74
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk74
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:46.698153+00:00
-- url     : https://prove2.me/theorems/536f2787-cb07-51a9-b77a-42590cb619fe
-- title:
--   Syracuse 15-step descent, wave 23 chunk 74 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 74 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_08.hex_03.Def_syracuseSevenMod32New30Step14Wave23Chunk74Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk74 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk74Classes) :
    syracuseStep^[15] n < n := by sorry
