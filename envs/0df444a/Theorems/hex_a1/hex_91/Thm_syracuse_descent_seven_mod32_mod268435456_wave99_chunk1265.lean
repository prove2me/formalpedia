-- Prove2me | Theorems.hex_a1.hex_91.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1265
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1265
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:33.595371+00:00
-- url     : https://prove2.me/theorems/a1915cef-78e2-5a22-b58b-3c75029c1719
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1265 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1265 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_74.hex_09.Def_syracuseSevenMod32New32Step18Wave99Chunk1265Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1265 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1265Classes) :
    syracuseStep^[19] n < n := by sorry
