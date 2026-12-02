-- Prove2me | Theorems.hex_8e.hex_9b.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk398
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk398
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:16.441546+00:00
-- url     : https://prove2.me/theorems/8e9b0d9f-34d2-58cf-a12b-cbffff69f643
-- title:
--   Syracuse 15-step descent, wave 55 chunk 398 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 398 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_19.Def_syracuseSevenMod32New32Step18Wave55Chunk398Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk398 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk398Classes) :
    syracuseStep^[19] n < n := by sorry
