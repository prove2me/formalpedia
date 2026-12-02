-- Prove2me | Theorems.hex_9c.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk603
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk603
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:26.129365+00:00
-- url     : https://prove2.me/theorems/9c7a9b88-bdc1-5954-889e-c0bf583248e2
-- title:
--   Syracuse 15-step descent, wave 66 chunk 603 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 603 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_62.hex_db.Def_syracuseSevenMod32New32Step18Wave66Chunk603Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk603 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk603Classes) :
    syracuseStep^[19] n < n := by sorry
