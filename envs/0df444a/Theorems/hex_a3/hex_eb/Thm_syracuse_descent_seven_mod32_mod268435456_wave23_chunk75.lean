-- Prove2me | Theorems.hex_a3.hex_eb.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk75
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk75
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:46.73222+00:00
-- url     : https://prove2.me/theorems/a3eb986b-3d9f-5167-83d9-6019c0934d52
-- title:
--   Syracuse 15-step descent, wave 23 chunk 75 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 75 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f7.hex_77.Def_syracuseSevenMod32New30Step14Wave23Chunk75Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk75 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk75Classes) :
    syracuseStep^[15] n < n := by sorry
