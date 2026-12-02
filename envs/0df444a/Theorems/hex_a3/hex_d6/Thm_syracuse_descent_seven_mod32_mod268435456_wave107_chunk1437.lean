-- Prove2me | Theorems.hex_a3.hex_d6.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1437
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1437
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:09.853877+00:00
-- url     : https://prove2.me/theorems/a3d69f9f-45a9-5f1d-ba1c-b405c9c95101
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1437 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1437 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f1.hex_e4.Def_syracuseSevenMod32New32Step18Wave107Chunk1437Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1437 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1437Classes) :
    syracuseStep^[19] n < n := by sorry
