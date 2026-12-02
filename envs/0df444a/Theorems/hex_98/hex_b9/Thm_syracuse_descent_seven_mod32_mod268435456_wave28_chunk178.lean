-- Prove2me | Theorems.hex_98.hex_b9.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk178
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk178
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:40.255224+00:00
-- url     : https://prove2.me/theorems/98b96033-3ac9-5a0e-8273-0c5fb1a630f0
-- title:
--   Syracuse 15-step descent, wave 28 chunk 178 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 178 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7a.hex_3d.Def_syracuseSevenMod32New30Step14Wave28Chunk178Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk178 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk178Classes) :
    syracuseStep^[15] n < n := by sorry
