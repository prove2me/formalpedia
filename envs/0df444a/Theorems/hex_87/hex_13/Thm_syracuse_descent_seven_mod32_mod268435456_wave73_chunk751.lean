-- Prove2me | Theorems.hex_87.hex_13.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk751
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk751
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:40.037161+00:00
-- url     : https://prove2.me/theorems/871336fe-8e3d-5e41-8912-13c7ac93b2c2
-- title:
--   Syracuse 15-step descent, wave 73 chunk 751 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 751 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_63.hex_8a.Def_syracuseSevenMod32New32Step18Wave73Chunk751Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk751 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk751Classes) :
    syracuseStep^[19] n < n := by sorry
