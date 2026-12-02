-- Prove2me | Theorems.hex_ce.hex_91.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk570
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk570
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:45.42318+00:00
-- url     : https://prove2.me/theorems/ce91f228-d76a-521b-8f9f-4e075c48025d
-- title:
--   Syracuse 15-step descent, wave 64 chunk 570 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 570 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bb.hex_82.Def_syracuseSevenMod32New32Step18Wave64Chunk570Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk570 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk570Classes) :
    syracuseStep^[19] n < n := by sorry
