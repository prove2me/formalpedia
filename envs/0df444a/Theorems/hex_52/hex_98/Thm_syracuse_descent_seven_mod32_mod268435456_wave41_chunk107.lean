-- Prove2me | Theorems.hex_52.hex_98.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk107
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk107
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:02.276163+00:00
-- url     : https://prove2.me/theorems/5298dd30-c4c9-5990-b268-1b7178964073
-- title:
--   Syracuse 15-step descent, wave 41 chunk 107 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 107 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_51.hex_4c.Def_syracuseSevenMod32New32Step18Wave41Chunk107Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk107 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk107Classes) :
    syracuseStep^[19] n < n := by sorry
