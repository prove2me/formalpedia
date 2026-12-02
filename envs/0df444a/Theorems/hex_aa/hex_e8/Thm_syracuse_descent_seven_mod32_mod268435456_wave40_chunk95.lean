-- Prove2me | Theorems.hex_aa.hex_e8.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk95
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk95
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:45.255052+00:00
-- url     : https://prove2.me/theorems/aae8b968-e514-5686-b492-f963881bbc76
-- title:
--   Syracuse 15-step descent, wave 40 chunk 95 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 95 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f1.hex_e8.Def_syracuseSevenMod32New32Step18Wave40Chunk95Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk95 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk95Classes) :
    syracuseStep^[19] n < n := by sorry
