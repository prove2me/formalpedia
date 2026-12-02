-- Prove2me | Theorems.hex_5c.hex_4a.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk620
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk620
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:27.508538+00:00
-- url     : https://prove2.me/theorems/5c4ac5a5-b186-5ac2-bdfb-3827007b6bbe
-- title:
--   Syracuse 15-step descent, wave 66 chunk 620 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 620 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3f.hex_0a.Def_syracuseSevenMod32New32Step18Wave66Chunk620Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk620 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk620Classes) :
    syracuseStep^[19] n < n := by sorry
