-- Prove2me | Theorems.hex_a5.hex_bd.Thm_syracuse_descent_seven_mod32_mod268435456_wave75_chunk784
-- name    : syracuse_descent_seven_mod32_mod268435456_wave75_chunk784
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:31:37.179601+00:00
-- url     : https://prove2.me/theorems/a5bd710a-054d-50c3-b125-857550482b6d
-- title:
--   Syracuse 15-step descent, wave 75 chunk 784 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 75 chunk 784 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_49.Def_syracuseSevenMod32New32Step18Wave75Chunk784Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave75_chunk784 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave75Chunk784Classes) :
    syracuseStep^[19] n < n := by sorry
