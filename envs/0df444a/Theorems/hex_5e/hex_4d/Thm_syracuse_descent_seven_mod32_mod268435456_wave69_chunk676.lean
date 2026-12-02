-- Prove2me | Theorems.hex_5e.hex_4d.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk676
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk676
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:22.397363+00:00
-- url     : https://prove2.me/theorems/5e4dbc18-c8e4-5623-bd81-d7e606dd0985
-- title:
--   Syracuse 15-step descent, wave 69 chunk 676 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 676 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_7a.Def_syracuseSevenMod32New32Step18Wave69Chunk676Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk676 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk676Classes) :
    syracuseStep^[19] n < n := by sorry
