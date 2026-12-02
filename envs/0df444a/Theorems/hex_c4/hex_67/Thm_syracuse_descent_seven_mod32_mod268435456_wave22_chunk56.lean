-- Prove2me | Theorems.hex_c4.hex_67.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk56
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk56
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:55.673551+00:00
-- url     : https://prove2.me/theorems/c467d476-b98b-5628-bb9d-1f65093d9cf8
-- title:
--   Syracuse 15-step descent, wave 22 chunk 56 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 56 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8d.hex_17.Def_syracuseSevenMod32New30Step14Wave22Chunk56Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk56 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk56Classes) :
    syracuseStep^[15] n < n := by sorry
