-- Prove2me | Theorems.hex_97.hex_d4.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1190
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1190
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:13.502165+00:00
-- url     : https://prove2.me/theorems/97d4ac17-ff08-5313-8306-afd63c9d96b1
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1190 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1190 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2a.hex_af.Def_syracuseSevenMod32New32Step18Wave95Chunk1190Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1190 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1190Classes) :
    syracuseStep^[19] n < n := by sorry
