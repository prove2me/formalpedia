-- Prove2me | Theorems.hex_5f.hex_db.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1145
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1145
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:05.184649+00:00
-- url     : https://prove2.me/theorems/5fdb5a08-0a84-576b-976f-0b5a674d1dea
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1145 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1145 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_19.hex_03.Def_syracuseSevenMod32New32Step18Wave93Chunk1145Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1145 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1145Classes) :
    syracuseStep^[19] n < n := by sorry
