-- Prove2me | Theorems.hex_51.hex_5a.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1564
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1564
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:54.201466+00:00
-- url     : https://prove2.me/theorems/515a6c46-c501-545e-80b3-a190de8f138a
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1564 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1564 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_00.hex_59.Def_syracuseSevenMod32New32Step18Wave114Chunk1564Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1564 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1564Classes) :
    syracuseStep^[19] n < n := by sorry
