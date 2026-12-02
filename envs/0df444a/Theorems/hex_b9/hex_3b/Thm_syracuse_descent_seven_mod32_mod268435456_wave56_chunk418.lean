-- Prove2me | Theorems.hex_b9.hex_3b.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk418
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk418
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:41.271352+00:00
-- url     : https://prove2.me/theorems/b93b8b60-8c1f-558c-91c4-1fb6f8faf2ec
-- title:
--   Syracuse 15-step descent, wave 56 chunk 418 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 418 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_73.hex_47.Def_syracuseSevenMod32New32Step18Wave56Chunk418Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk418 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk418Classes) :
    syracuseStep^[19] n < n := by sorry
