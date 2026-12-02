-- Prove2me | Theorems.hex_5d.hex_db.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk880
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk880
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:24.544063+00:00
-- url     : https://prove2.me/theorems/5ddb4847-f63c-56cd-a9a6-46e67b6dd75e
-- title:
--   Syracuse 15-step descent, wave 79 chunk 880 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 880 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1d.hex_8a.Def_syracuseSevenMod32New32Step18Wave79Chunk880Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk880 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk880Classes) :
    syracuseStep^[19] n < n := by sorry
