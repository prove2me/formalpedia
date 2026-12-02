-- Prove2me | Theorems.hex_4e.hex_11.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk134
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk134
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:12.378167+00:00
-- url     : https://prove2.me/theorems/4e110f38-41eb-5747-a1ac-4af7157cecde
-- title:
--   Syracuse 15-step descent, wave 8 chunk 134 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 134 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_88.hex_ef.Def_syracuseSevenMod32New28Step14Wave8Chunk134Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk134 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk134Classes) :
    syracuseStep^[15] n < n := by sorry
