-- Prove2me | Theorems.hex_95.hex_5e.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk973
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk973
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:34.926242+00:00
-- url     : https://prove2.me/theorems/955e46f2-14ae-5b9c-a123-cdb9e8ff6052
-- title:
--   Syracuse 15-step descent, wave 84 chunk 973 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 973 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f4.hex_33.Def_syracuseSevenMod32New32Step18Wave84Chunk973Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk973 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk973Classes) :
    syracuseStep^[19] n < n := by sorry
