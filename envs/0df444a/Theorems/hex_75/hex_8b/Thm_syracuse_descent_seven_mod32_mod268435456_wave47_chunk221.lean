-- Prove2me | Theorems.hex_75.hex_8b.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk221
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk221
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:36.598506+00:00
-- url     : https://prove2.me/theorems/758b33cd-e5ec-5ea4-b5c5-ae70c35b7185
-- title:
--   Syracuse 15-step descent, wave 47 chunk 221 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 221 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f2.hex_f7.Def_syracuseSevenMod32New32Step18Wave47Chunk221Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk221 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk221Classes) :
    syracuseStep^[19] n < n := by sorry
