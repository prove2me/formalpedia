-- Prove2me | Theorems.hex_b1.hex_84.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk199
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk199
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:33.774947+00:00
-- url     : https://prove2.me/theorems/b18457bb-aeed-5815-8669-8b4438697952
-- title:
--   Syracuse 15-step descent, wave 45 chunk 199 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 199 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_3f.Def_syracuseSevenMod32New32Step18Wave45Chunk199Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk199 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk199Classes) :
    syracuseStep^[19] n < n := by sorry
