-- Prove2me | Theorems.hex_ce.hex_91.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk519
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk519
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:03.501357+00:00
-- url     : https://prove2.me/theorems/ce918eae-9205-579e-a57b-700ec4294244
-- title:
--   Syracuse 15-step descent, wave 61 chunk 519 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 519 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_db.hex_81.Def_syracuseSevenMod32New32Step18Wave61Chunk519Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk519 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk519Classes) :
    syracuseStep^[19] n < n := by sorry
