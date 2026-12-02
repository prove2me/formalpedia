-- Prove2me | Theorems.hex_7a.hex_2f.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk213
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk213
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:23.816026+00:00
-- url     : https://prove2.me/theorems/7a2fa2d2-d1c1-5f4e-9f44-6288b4ace921
-- title:
--   Syracuse 15-step descent, wave 30 chunk 213 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 213 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_65.hex_99.Def_syracuseSevenMod32New30Step14Wave30Chunk213Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk213 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk213Classes) :
    syracuseStep^[15] n < n := by sorry
