-- Prove2me | Theorems.hex_73.hex_fe.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk928
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk928
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:24.837148+00:00
-- url     : https://prove2.me/theorems/73fee478-cc40-5176-a4bd-68fb81058bf5
-- title:
--   Syracuse 15-step descent, wave 82 chunk 928 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 928 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_79.hex_a0.Def_syracuseSevenMod32New32Step18Wave82Chunk928Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk928 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk928Classes) :
    syracuseStep^[19] n < n := by sorry
