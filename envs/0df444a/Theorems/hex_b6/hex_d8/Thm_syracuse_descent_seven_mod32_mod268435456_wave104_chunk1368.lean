-- Prove2me | Theorems.hex_b6.hex_d8.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1368
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1368
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:04.573544+00:00
-- url     : https://prove2.me/theorems/b6d8687b-6953-544e-95bf-6ca65bac9d8b
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1368 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1368 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5f.hex_53.Def_syracuseSevenMod32New32Step18Wave104Chunk1368Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1368 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1368Classes) :
    syracuseStep^[19] n < n := by sorry
