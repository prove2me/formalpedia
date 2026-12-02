-- Prove2me | Theorems.hex_69.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk613
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk613
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:26.763895+00:00
-- url     : https://prove2.me/theorems/69f19c89-0286-53c4-af69-74cb9c53138d
-- title:
--   Syracuse 15-step descent, wave 66 chunk 613 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 613 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4f.hex_99.Def_syracuseSevenMod32New32Step18Wave66Chunk613Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk613 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk613Classes) :
    syracuseStep^[19] n < n := by sorry
