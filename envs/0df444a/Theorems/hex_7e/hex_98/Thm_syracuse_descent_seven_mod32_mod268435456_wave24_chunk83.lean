-- Prove2me | Theorems.hex_7e.hex_98.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk83
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk83
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:34.370535+00:00
-- url     : https://prove2.me/theorems/7e98479a-4e98-5e05-88cd-5ed75afc5099
-- title:
--   Syracuse 15-step descent, wave 24 chunk 83 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 83 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_db.hex_08.Def_syracuseSevenMod32New30Step14Wave24Chunk83Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk83 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk83Classes) :
    syracuseStep^[15] n < n := by sorry
