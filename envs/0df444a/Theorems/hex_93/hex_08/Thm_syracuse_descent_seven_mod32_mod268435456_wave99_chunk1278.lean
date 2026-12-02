-- Prove2me | Theorems.hex_93.hex_08.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1278
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1278
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:35.235592+00:00
-- url     : https://prove2.me/theorems/9308df70-a3fd-5765-b02c-405afb5f5868
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1278 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1278 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_ca.Def_syracuseSevenMod32New32Step18Wave99Chunk1278Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1278 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1278Classes) :
    syracuseStep^[19] n < n := by sorry
