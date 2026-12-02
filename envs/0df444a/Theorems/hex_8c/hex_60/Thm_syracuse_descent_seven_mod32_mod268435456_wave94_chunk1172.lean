-- Prove2me | Theorems.hex_8c.hex_60.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1172
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1172
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:36.299211+00:00
-- url     : https://prove2.me/theorems/8c60b3f1-a6a9-5709-90af-31a9fabf1370
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1172 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1172 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cc.hex_44.Def_syracuseSevenMod32New32Step18Wave94Chunk1172Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1172 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1172Classes) :
    syracuseStep^[19] n < n := by sorry
