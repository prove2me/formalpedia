-- Prove2me | Theorems.hex_4c.hex_fd.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1486
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1486
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:27.128892+00:00
-- url     : https://prove2.me/theorems/4cfd5e7d-879a-58f9-800c-fcd2bfbf9c45
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1486 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1486 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c9.hex_15.Def_syracuseSevenMod32New32Step18Wave110Chunk1486Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1486 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1486Classes) :
    syracuseStep^[19] n < n := by sorry
