-- Prove2me | Theorems.hex_a6.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk209
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk209
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:23.385823+00:00
-- url     : https://prove2.me/theorems/a67aad48-b596-5474-9713-bed92e0d1947
-- title:
--   Syracuse 15-step descent, wave 30 chunk 209 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 209 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_71.hex_9b.Def_syracuseSevenMod32New30Step14Wave30Chunk209Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk209 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk209Classes) :
    syracuseStep^[15] n < n := by sorry
