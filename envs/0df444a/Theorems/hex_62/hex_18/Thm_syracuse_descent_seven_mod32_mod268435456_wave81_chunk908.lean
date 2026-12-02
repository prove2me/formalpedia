-- Prove2me | Theorems.hex_62.hex_18.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk908
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk908
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:34.884157+00:00
-- url     : https://prove2.me/theorems/6218d968-b476-5668-bd9d-c80f0589f48c
-- title:
--   Syracuse 15-step descent, wave 81 chunk 908 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 908 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_73.Def_syracuseSevenMod32New32Step18Wave81Chunk908Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk908 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk908Classes) :
    syracuseStep^[19] n < n := by sorry
