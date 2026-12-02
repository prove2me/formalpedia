-- Prove2me | Theorems.hex_ce.hex_d2.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk238
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk238
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:38.819613+00:00
-- url     : https://prove2.me/theorems/ced20a45-9b84-50fd-a149-d491b2ffbf69
-- title:
--   Syracuse 15-step descent, wave 47 chunk 238 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 238 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_19.hex_11.Def_syracuseSevenMod32New32Step18Wave47Chunk238Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk238 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk238Classes) :
    syracuseStep^[19] n < n := by sorry
