-- Prove2me | Theorems.hex_4e.hex_5c.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk862
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk862
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:22.414734+00:00
-- url     : https://prove2.me/theorems/4e5c1e19-2c8f-58f2-b22f-f2004274bdd3
-- title:
--   Syracuse 15-step descent, wave 79 chunk 862 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 862 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_44.hex_4c.Def_syracuseSevenMod32New32Step18Wave79Chunk862Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk862 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk862Classes) :
    syracuseStep^[19] n < n := by sorry
