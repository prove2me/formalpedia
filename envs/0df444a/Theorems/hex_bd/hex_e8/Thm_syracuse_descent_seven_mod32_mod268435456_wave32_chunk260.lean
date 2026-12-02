-- Prove2me | Theorems.hex_bd.hex_e8.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk260
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk260
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:57.399349+00:00
-- url     : https://prove2.me/theorems/bde813dc-79e9-5745-9795-c1e8bc1b6382
-- title:
--   Syracuse 15-step descent, wave 32 chunk 260 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 260 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1d.hex_f1.Def_syracuseSevenMod32New30Step14Wave32Chunk260Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk260 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk260Classes) :
    syracuseStep^[15] n < n := by sorry
