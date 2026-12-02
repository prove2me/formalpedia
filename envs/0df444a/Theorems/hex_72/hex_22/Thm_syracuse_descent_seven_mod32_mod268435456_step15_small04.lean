-- Prove2me | Theorems.hex_72.hex_22.Thm_syracuse_descent_seven_mod32_mod268435456_step15_small04
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_small04
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:35:25.689027+00:00
-- url     : https://prove2.me/theorems/7222af4d-7c63-599a-8881-286d57d23eff
-- title:
--   Syracuse 15-step descent on small chunk 4 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in small chunk 4 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_62.hex_d9.Def_syracuseSevenMod32New28Step14Small04Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_small04 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Small04Classes) :
    syracuseStep^[15] n < n := by sorry
