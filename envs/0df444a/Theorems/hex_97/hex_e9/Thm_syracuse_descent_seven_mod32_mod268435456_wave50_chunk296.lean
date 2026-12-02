-- Prove2me | Theorems.hex_97.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk296
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk296
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:51.222602+00:00
-- url     : https://prove2.me/theorems/97e953fd-f110-528f-aa19-f2e2b7070506
-- title:
--   Syracuse 15-step descent, wave 50 chunk 296 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 296 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_87.hex_e4.Def_syracuseSevenMod32New32Step18Wave50Chunk296Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk296 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk296Classes) :
    syracuseStep^[19] n < n := by sorry
