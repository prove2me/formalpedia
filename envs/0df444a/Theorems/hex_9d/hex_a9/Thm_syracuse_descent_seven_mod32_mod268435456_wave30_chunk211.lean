-- Prove2me | Theorems.hex_9d.hex_a9.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk211
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk211
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:23.875358+00:00
-- url     : https://prove2.me/theorems/9da90f12-fbfc-51e1-a522-1e068f0a0848
-- title:
--   Syracuse 15-step descent, wave 30 chunk 211 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 211 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_26.hex_4a.Def_syracuseSevenMod32New30Step14Wave30Chunk211Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk211 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk211Classes) :
    syracuseStep^[15] n < n := by sorry
