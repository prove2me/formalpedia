-- Prove2me | Theorems.hex_4b.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk820
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk820
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:07.434292+00:00
-- url     : https://prove2.me/theorems/4bc66877-3f18-55a3-af59-5fed15f1d858
-- title:
--   Syracuse 15-step descent, wave 76 chunk 820 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 820 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ec.hex_f3.Def_syracuseSevenMod32New32Step18Wave76Chunk820Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk820 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk820Classes) :
    syracuseStep^[19] n < n := by sorry
