-- Prove2me | Theorems.hex_af.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk437
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk437
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.28635+00:00
-- url     : https://prove2.me/theorems/aff52e89-1419-5a20-b2c2-48e517bbd66a
-- title:
--   Syracuse 15-step descent, wave 57 chunk 437 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 437 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2b.hex_82.Def_syracuseSevenMod32New32Step18Wave57Chunk437Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk437 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk437Classes) :
    syracuseStep^[19] n < n := by sorry
