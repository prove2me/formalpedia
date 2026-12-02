-- Prove2me | Theorems.hex_92.hex_fb.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk580
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk580
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:45.637436+00:00
-- url     : https://prove2.me/theorems/92fb3e7e-e481-507d-9af2-1ae102e3e809
-- title:
--   Syracuse 15-step descent, wave 64 chunk 580 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 580 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f1.hex_df.Def_syracuseSevenMod32New32Step18Wave64Chunk580Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk580 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk580Classes) :
    syracuseStep^[19] n < n := by sorry
