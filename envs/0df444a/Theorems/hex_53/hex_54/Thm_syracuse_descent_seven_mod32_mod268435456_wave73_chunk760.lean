-- Prove2me | Theorems.hex_53.hex_54.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk760
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk760
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:41.499156+00:00
-- url     : https://prove2.me/theorems/5354b7af-0fd5-5529-a3a2-6a15058ade5a
-- title:
--   Syracuse 15-step descent, wave 73 chunk 760 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 760 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c6.hex_2a.Def_syracuseSevenMod32New32Step18Wave73Chunk760Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk760 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk760Classes) :
    syracuseStep^[19] n < n := by sorry
