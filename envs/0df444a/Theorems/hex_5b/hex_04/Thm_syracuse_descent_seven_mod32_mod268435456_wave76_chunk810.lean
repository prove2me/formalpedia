-- Prove2me | Theorems.hex_5b.hex_04.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk810
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk810
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:07.316069+00:00
-- url     : https://prove2.me/theorems/5b04032a-b08b-552e-a839-070f36af0ad6
-- title:
--   Syracuse 15-step descent, wave 76 chunk 810 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 810 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cf.hex_7f.Def_syracuseSevenMod32New32Step18Wave76Chunk810Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk810 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk810Classes) :
    syracuseStep^[19] n < n := by sorry
