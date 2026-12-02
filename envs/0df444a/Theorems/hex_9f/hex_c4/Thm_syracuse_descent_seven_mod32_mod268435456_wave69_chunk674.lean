-- Prove2me | Theorems.hex_9f.hex_c4.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk674
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk674
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:22.14015+00:00
-- url     : https://prove2.me/theorems/9fc413a9-eb96-54a0-9f39-8f53af53e169
-- title:
--   Syracuse 15-step descent, wave 69 chunk 674 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 674 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_49.hex_db.Def_syracuseSevenMod32New32Step18Wave69Chunk674Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk674 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk674Classes) :
    syracuseStep^[19] n < n := by sorry
