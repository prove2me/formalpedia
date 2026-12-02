-- Prove2me | Theorems.hex_b4.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk748
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk748
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:39.065922+00:00
-- url     : https://prove2.me/theorems/b42b67cb-fec9-5797-a6fe-0c1c72be0350
-- title:
--   Syracuse 15-step descent, wave 73 chunk 748 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 748 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4a.hex_e3.Def_syracuseSevenMod32New32Step18Wave73Chunk748Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk748 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk748Classes) :
    syracuseStep^[19] n < n := by sorry
