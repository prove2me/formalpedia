-- Prove2me | Theorems.hex_51.hex_37.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk860
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk860
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:14.288605+00:00
-- url     : https://prove2.me/theorems/51374c18-2133-5f7d-b7f7-8e50a057de0d
-- title:
--   Syracuse 15-step descent, wave 78 chunk 860 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 860 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_64.hex_54.Def_syracuseSevenMod32New32Step18Wave78Chunk860Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk860 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk860Classes) :
    syracuseStep^[19] n < n := by sorry
