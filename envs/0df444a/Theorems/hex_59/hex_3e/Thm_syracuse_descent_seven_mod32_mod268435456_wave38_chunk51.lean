-- Prove2me | Theorems.hex_59.hex_3e.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk51
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk51
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:25.248153+00:00
-- url     : https://prove2.me/theorems/593e3403-0674-5ac3-8893-38d056f6e622
-- title:
--   Syracuse 15-step descent, wave 38 chunk 51 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 51 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_34.hex_eb.Def_syracuseSevenMod32New32Step18Wave38Chunk51Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk51 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk51Classes) :
    syracuseStep^[19] n < n := by sorry
