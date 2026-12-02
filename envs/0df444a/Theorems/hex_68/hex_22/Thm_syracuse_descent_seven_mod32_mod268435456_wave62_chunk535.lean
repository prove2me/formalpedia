-- Prove2me | Theorems.hex_68.hex_22.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk535
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk535
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:42.183586+00:00
-- url     : https://prove2.me/theorems/68227243-f402-5da8-928d-89caec065637
-- title:
--   Syracuse 15-step descent, wave 62 chunk 535 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 535 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6b.hex_2f.Def_syracuseSevenMod32New32Step18Wave62Chunk535Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk535 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk535Classes) :
    syracuseStep^[19] n < n := by sorry
