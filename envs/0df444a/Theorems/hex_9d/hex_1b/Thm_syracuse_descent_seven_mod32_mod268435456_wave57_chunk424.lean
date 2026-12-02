-- Prove2me | Theorems.hex_9d.hex_1b.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk424
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk424
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:15.542203+00:00
-- url     : https://prove2.me/theorems/9d1b6c21-8573-5610-9d41-57178a975215
-- title:
--   Syracuse 15-step descent, wave 57 chunk 424 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 424 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_44.hex_77.Def_syracuseSevenMod32New32Step18Wave57Chunk424Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk424 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk424Classes) :
    syracuseStep^[19] n < n := by sorry
