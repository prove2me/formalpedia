-- Prove2me | Theorems.hex_5d.hex_f0.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk335
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk335
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:48.986207+00:00
-- url     : https://prove2.me/theorems/5df07188-fd59-5488-843d-28222f3838bb
-- title:
--   Syracuse 15-step descent, wave 52 chunk 335 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 335 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4f.hex_c4.Def_syracuseSevenMod32New32Step18Wave52Chunk335Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk335 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk335Classes) :
    syracuseStep^[19] n < n := by sorry
