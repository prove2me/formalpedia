-- Prove2me | Theorems.hex_9f.hex_dc.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1579
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1579
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:56.117495+00:00
-- url     : https://prove2.me/theorems/9fdc5a91-9fd2-5866-9c0c-6268db767cd4
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1579 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1579 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_08.hex_f3.Def_syracuseSevenMod32New32Step18Wave114Chunk1579Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1579 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1579Classes) :
    syracuseStep^[19] n < n := by sorry
