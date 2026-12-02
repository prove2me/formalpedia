-- Prove2me | Theorems.hex_4f.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk214
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk214
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:22:00.268289+00:00
-- url     : https://prove2.me/theorems/4ff54e00-3993-5744-8842-3b1be939ca15
-- title:
--   Syracuse 15-step descent, wave 46 chunk 214 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 214 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ae.hex_3b.Def_syracuseSevenMod32New32Step18Wave46Chunk214Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk214 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk214Classes) :
    syracuseStep^[19] n < n := by sorry
