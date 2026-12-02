-- Prove2me | Theorems.hex_53.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk976
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk976
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:35.481825+00:00
-- url     : https://prove2.me/theorems/537a79ab-6ad6-5ddc-bc5a-422d1999133f
-- title:
--   Syracuse 15-step descent, wave 84 chunk 976 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 976 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e9.hex_a5.Def_syracuseSevenMod32New32Step18Wave84Chunk976Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk976 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk976Classes) :
    syracuseStep^[19] n < n := by sorry
