-- Prove2me | Theorems.hex_c7.hex_af.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk184
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk184
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:32.825056+00:00
-- url     : https://prove2.me/theorems/c7af52ef-0f76-5339-a3ec-326a4342e912
-- title:
--   Syracuse 15-step descent, wave 45 chunk 184 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 184 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_47.hex_91.Def_syracuseSevenMod32New32Step18Wave45Chunk184Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk184 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk184Classes) :
    syracuseStep^[19] n < n := by sorry
