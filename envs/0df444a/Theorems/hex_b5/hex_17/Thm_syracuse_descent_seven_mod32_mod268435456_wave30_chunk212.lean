-- Prove2me | Theorems.hex_b5.hex_17.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk212
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk212
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:23.369289+00:00
-- url     : https://prove2.me/theorems/b5170d76-db1b-50b3-bcdc-25f52321c1bd
-- title:
--   Syracuse 15-step descent, wave 30 chunk 212 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 212 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bf.hex_db.Def_syracuseSevenMod32New30Step14Wave30Chunk212Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk212 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk212Classes) :
    syracuseStep^[15] n < n := by sorry
