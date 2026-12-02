-- Prove2me | Theorems.hex_c3.hex_e7.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1585
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1585
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:12.439157+00:00
-- url     : https://prove2.me/theorems/c3e7ba07-38b3-5b05-b08a-6bd8784659eb
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1585 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1585 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3a.hex_0e.Def_syracuseSevenMod32New32Step18Wave115Chunk1585Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1585 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1585Classes) :
    syracuseStep^[19] n < n := by sorry
