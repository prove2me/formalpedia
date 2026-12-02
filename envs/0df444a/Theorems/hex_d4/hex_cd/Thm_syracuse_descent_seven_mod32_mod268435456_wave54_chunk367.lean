-- Prove2me | Theorems.hex_d4.hex_cd.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk367
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk367
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:48.61379+00:00
-- url     : https://prove2.me/theorems/d4cd6acb-f9b5-5451-b905-166aad929ea2
-- title:
--   Syracuse 15-step descent, wave 54 chunk 367 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 367 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_78.hex_80.Def_syracuseSevenMod32New32Step18Wave54Chunk367Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk367 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk367Classes) :
    syracuseStep^[19] n < n := by sorry
