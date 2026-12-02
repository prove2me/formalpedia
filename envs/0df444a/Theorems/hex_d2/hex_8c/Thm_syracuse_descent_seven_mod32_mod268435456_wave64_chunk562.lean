-- Prove2me | Theorems.hex_d2.hex_8c.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk562
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk562
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:43.906009+00:00
-- url     : https://prove2.me/theorems/d28ccdc3-1972-56ef-95cd-64bbf8b50a17
-- title:
--   Syracuse 15-step descent, wave 64 chunk 562 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 562 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0f.hex_e4.Def_syracuseSevenMod32New32Step18Wave64Chunk562Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk562 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk562Classes) :
    syracuseStep^[19] n < n := by sorry
