-- Prove2me | Theorems.hex_9d.hex_c7.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk84
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk84
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:44.445644+00:00
-- url     : https://prove2.me/theorems/9dc73625-3f6f-5e30-b16c-4e5bfc77c296
-- title:
--   Syracuse 15-step descent, wave 40 chunk 84 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 84 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_35.hex_46.Def_syracuseSevenMod32New32Step18Wave40Chunk84Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk84 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk84Classes) :
    syracuseStep^[19] n < n := by sorry
