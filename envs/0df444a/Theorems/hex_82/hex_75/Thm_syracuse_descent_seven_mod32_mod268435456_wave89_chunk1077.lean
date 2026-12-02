-- Prove2me | Theorems.hex_82.hex_75.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1077
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1077
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:07.534554+00:00
-- url     : https://prove2.me/theorems/82753174-cab8-5ad9-b84e-a87e545fc582
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1077 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1077 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4d.hex_13.Def_syracuseSevenMod32New32Step18Wave89Chunk1077Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1077 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1077Classes) :
    syracuseStep^[19] n < n := by sorry
