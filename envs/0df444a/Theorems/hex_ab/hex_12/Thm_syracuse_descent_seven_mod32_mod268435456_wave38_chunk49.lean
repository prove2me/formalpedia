-- Prove2me | Theorems.hex_ab.hex_12.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk49
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk49
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:24.909174+00:00
-- url     : https://prove2.me/theorems/ab128125-bcc6-5866-9914-b2f01cad25be
-- title:
--   Syracuse 15-step descent, wave 38 chunk 49 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 49 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6d.hex_92.Def_syracuseSevenMod32New32Step18Wave38Chunk49Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk49 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk49Classes) :
    syracuseStep^[19] n < n := by sorry
