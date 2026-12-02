-- Prove2me | Theorems.hex_b3.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk822
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk822
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:32.817586+00:00
-- url     : https://prove2.me/theorems/b3f144a2-27e7-5fde-abaa-e7d417ce6428
-- title:
--   Syracuse 15-step descent, wave 77 chunk 822 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 822 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e5.hex_a4.Def_syracuseSevenMod32New32Step18Wave77Chunk822Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk822 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk822Classes) :
    syracuseStep^[19] n < n := by sorry
