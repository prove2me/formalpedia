-- Prove2me | Theorems.hex_56.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1414
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1414
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:56.613913+00:00
-- url     : https://prove2.me/theorems/5694ec26-b6e2-598a-896a-49d419b51250
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1414 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1414 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_48.hex_15.Def_syracuseSevenMod32New32Step18Wave106Chunk1414Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1414 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1414Classes) :
    syracuseStep^[19] n < n := by sorry
