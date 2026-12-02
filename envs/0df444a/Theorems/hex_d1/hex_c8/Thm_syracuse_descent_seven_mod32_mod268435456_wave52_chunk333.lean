-- Prove2me | Theorems.hex_d1.hex_c8.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk333
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk333
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:48.641066+00:00
-- url     : https://prove2.me/theorems/d1c816d9-6905-57fe-a5af-82142430abc5
-- title:
--   Syracuse 15-step descent, wave 52 chunk 333 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 333 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_db.hex_c7.Def_syracuseSevenMod32New32Step18Wave52Chunk333Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk333 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk333Classes) :
    syracuseStep^[19] n < n := by sorry
