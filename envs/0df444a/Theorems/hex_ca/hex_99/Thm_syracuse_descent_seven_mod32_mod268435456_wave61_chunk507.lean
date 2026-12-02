-- Prove2me | Theorems.hex_ca.hex_99.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk507
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk507
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:01.315975+00:00
-- url     : https://prove2.me/theorems/ca990f62-2f26-59fa-9739-5b380154499a
-- title:
--   Syracuse 15-step descent, wave 61 chunk 507 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 507 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_dc.Def_syracuseSevenMod32New32Step18Wave61Chunk507Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk507 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk507Classes) :
    syracuseStep^[19] n < n := by sorry
