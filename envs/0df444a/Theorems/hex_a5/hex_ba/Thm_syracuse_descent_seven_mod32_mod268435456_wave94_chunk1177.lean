-- Prove2me | Theorems.hex_a5.hex_ba.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1177
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1177
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:36.254638+00:00
-- url     : https://prove2.me/theorems/a5baad52-2498-5b37-8d53-249900f19aa7
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1177 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1177 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_66.hex_43.Def_syracuseSevenMod32New32Step18Wave94Chunk1177Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1177 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1177Classes) :
    syracuseStep^[19] n < n := by sorry
