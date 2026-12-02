-- Prove2me | Theorems.hex_94.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk244
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk244
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:55.065335+00:00
-- url     : https://prove2.me/theorems/9469a870-3941-5db8-a1e6-3bbb25a40e55
-- title:
--   Syracuse 15-step descent, wave 32 chunk 244 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 244 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4a.hex_9c.Def_syracuseSevenMod32New30Step14Wave32Chunk244Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk244 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk244Classes) :
    syracuseStep^[15] n < n := by sorry
