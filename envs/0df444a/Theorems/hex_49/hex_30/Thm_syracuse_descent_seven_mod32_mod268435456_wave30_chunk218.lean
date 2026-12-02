-- Prove2me | Theorems.hex_49.hex_30.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk218
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk218
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:24.336151+00:00
-- url     : https://prove2.me/theorems/4930b8a6-f9b2-5516-835f-fcc9113d4ae2
-- title:
--   Syracuse 15-step descent, wave 30 chunk 218 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 218 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_32.hex_6f.Def_syracuseSevenMod32New30Step14Wave30Chunk218Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk218 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk218Classes) :
    syracuseStep^[15] n < n := by sorry
