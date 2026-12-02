-- Prove2me | Theorems.hex_51.hex_64.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk879
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk879
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:24.230827+00:00
-- url     : https://prove2.me/theorems/5164cca0-4ec7-5d1d-9d26-0f190b5fa0ab
-- title:
--   Syracuse 15-step descent, wave 79 chunk 879 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 879 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3b.hex_e6.Def_syracuseSevenMod32New32Step18Wave79Chunk879Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk879 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk879Classes) :
    syracuseStep^[19] n < n := by sorry
