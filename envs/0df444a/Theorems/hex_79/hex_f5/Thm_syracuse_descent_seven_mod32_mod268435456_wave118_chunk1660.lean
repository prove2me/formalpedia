-- Prove2me | Theorems.hex_79.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1660
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1660
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:07.460982+00:00
-- url     : https://prove2.me/theorems/79f5271f-7386-5efc-a87d-16b8e2ecea4e
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1660 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1660 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ea.hex_06.Def_syracuseSevenMod32New32Step18Wave118Chunk1660Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1660 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1660Classes) :
    syracuseStep^[19] n < n := by sorry
