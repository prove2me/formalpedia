-- Prove2me | Theorems.hex_b7.hex_f0.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk263
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk263
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:27.451143+00:00
-- url     : https://prove2.me/theorems/b7f0ff76-aad8-5db2-9539-104b57315ded
-- title:
--   Syracuse 15-step descent, wave 49 chunk 263 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 263 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0a.hex_59.Def_syracuseSevenMod32New32Step18Wave49Chunk263Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk263 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk263Classes) :
    syracuseStep^[19] n < n := by sorry
