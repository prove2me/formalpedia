-- Prove2me | Theorems.hex_a2.hex_e6.Thm_syracuse_descent_seven_mod32_mod268435456_step15_small03
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_small03
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:35:13.172166+00:00
-- url     : https://prove2.me/theorems/a2e6c7ce-3ca1-561c-842f-b7ad157ff139
-- title:
--   Syracuse 15-step descent on small chunk 3 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in small chunk 3 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_48.hex_b0.Def_syracuseSevenMod32New28Step14Small03Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_small03 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Small03Classes) :
    syracuseStep^[15] n < n := by sorry
