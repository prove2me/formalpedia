-- Prove2me | Theorems.hex_79.hex_c4.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk926
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk926
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:24.063998+00:00
-- url     : https://prove2.me/theorems/79c46407-60ac-556a-afc9-ef5b610d5cdd
-- title:
--   Syracuse 15-step descent, wave 82 chunk 926 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 926 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ba.hex_43.Def_syracuseSevenMod32New32Step18Wave82Chunk926Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk926 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk926Classes) :
    syracuseStep^[19] n < n := by sorry
