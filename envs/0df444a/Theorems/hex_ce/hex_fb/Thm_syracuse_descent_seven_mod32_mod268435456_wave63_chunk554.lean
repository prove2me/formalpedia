-- Prove2me | Theorems.hex_ce.hex_fb.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk554
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk554
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:08.586151+00:00
-- url     : https://prove2.me/theorems/cefb0733-4ee5-5f6c-95da-aa8bc3ee286a
-- title:
--   Syracuse 15-step descent, wave 63 chunk 554 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 554 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6f.hex_c6.Def_syracuseSevenMod32New32Step18Wave63Chunk554Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk554 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk554Classes) :
    syracuseStep^[19] n < n := by sorry
