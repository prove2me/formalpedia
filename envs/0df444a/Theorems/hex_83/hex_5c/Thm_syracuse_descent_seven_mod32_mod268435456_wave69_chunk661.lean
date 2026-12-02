-- Prove2me | Theorems.hex_83.hex_5c.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk661
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk661
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:20.45564+00:00
-- url     : https://prove2.me/theorems/835c627a-2a5c-5388-9fcb-d656a3365bbc
-- title:
--   Syracuse 15-step descent, wave 69 chunk 661 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 661 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d9.hex_f7.Def_syracuseSevenMod32New32Step18Wave69Chunk661Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk661 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk661Classes) :
    syracuseStep^[19] n < n := by sorry
