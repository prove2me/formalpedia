-- Prove2me | Theorems.hex_c3.hex_f7.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1730
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1730
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:49.946333+00:00
-- url     : https://prove2.me/theorems/c3f7a309-e5ad-50c3-aa97-fee3fecfa228
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1730 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1730 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1f.hex_90.Def_syracuseSevenMod32New32Step18Wave122Chunk1730Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1730 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1730Classes) :
    syracuseStep^[19] n < n := by sorry
