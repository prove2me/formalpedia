-- Prove2me | Theorems.hex_95.hex_8e.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk740
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk740
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:06.961351+00:00
-- url     : https://prove2.me/theorems/958e63cf-1ebd-5add-85cc-00215cdb289a
-- title:
--   Syracuse 15-step descent, wave 72 chunk 740 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 740 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_93.hex_1f.Def_syracuseSevenMod32New32Step18Wave72Chunk740Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk740 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk740Classes) :
    syracuseStep^[19] n < n := by sorry
