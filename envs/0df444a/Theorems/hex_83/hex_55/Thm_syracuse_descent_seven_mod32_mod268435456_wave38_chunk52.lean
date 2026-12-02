-- Prove2me | Theorems.hex_83.hex_55.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk52
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk52
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:25.407803+00:00
-- url     : https://prove2.me/theorems/83558feb-715b-5d9b-b29c-34bd44fdcfbb
-- title:
--   Syracuse 15-step descent, wave 38 chunk 52 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 52 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_97.hex_f8.Def_syracuseSevenMod32New32Step18Wave38Chunk52Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk52 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk52Classes) :
    syracuseStep^[19] n < n := by sorry
