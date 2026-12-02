-- Prove2me | Theorems.hex_4e.hex_7f.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk675
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk675
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:23.19767+00:00
-- url     : https://prove2.me/theorems/4e7f5c89-f325-5c4a-b57a-d5b14cffb614
-- title:
--   Syracuse 15-step descent, wave 69 chunk 675 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 675 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5d.hex_db.Def_syracuseSevenMod32New32Step18Wave69Chunk675Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk675 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk675Classes) :
    syracuseStep^[19] n < n := by sorry
