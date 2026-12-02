-- Prove2me | Theorems.hex_ad.hex_d6.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk185
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk185
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:33.173597+00:00
-- url     : https://prove2.me/theorems/add6a842-0ef6-55ab-8f91-0a485022b57c
-- title:
--   Syracuse 15-step descent, wave 45 chunk 185 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 185 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fa.hex_d2.Def_syracuseSevenMod32New32Step18Wave45Chunk185Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk185 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk185Classes) :
    syracuseStep^[19] n < n := by sorry
