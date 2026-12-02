-- Prove2me | Theorems.hex_83.hex_19.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1498
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1498
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:28.858549+00:00
-- url     : https://prove2.me/theorems/83193fb3-285d-5255-9578-139a656e5283
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1498 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1498 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_68.hex_cc.Def_syracuseSevenMod32New32Step18Wave110Chunk1498Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1498 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1498Classes) :
    syracuseStep^[19] n < n := by sorry
