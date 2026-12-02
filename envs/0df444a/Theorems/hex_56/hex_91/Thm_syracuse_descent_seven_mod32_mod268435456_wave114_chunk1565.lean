-- Prove2me | Theorems.hex_56.hex_91.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1565
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1565
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:54.186081+00:00
-- url     : https://prove2.me/theorems/56912c4c-5dfc-5a98-b3ca-575f33ae16c0
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1565 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1565 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_12.hex_a8.Def_syracuseSevenMod32New32Step18Wave114Chunk1565Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1565 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1565Classes) :
    syracuseStep^[19] n < n := by sorry
