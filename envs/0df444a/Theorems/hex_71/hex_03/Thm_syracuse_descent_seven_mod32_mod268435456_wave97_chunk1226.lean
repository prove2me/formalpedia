-- Prove2me | Theorems.hex_71.hex_03.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1226
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1226
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:27.841884+00:00
-- url     : https://prove2.me/theorems/71034a12-dab0-5280-bd5a-75f14ca8d7f9
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1226 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1226 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_12.hex_7c.Def_syracuseSevenMod32New32Step18Wave97Chunk1226Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1226 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1226Classes) :
    syracuseStep^[19] n < n := by sorry
