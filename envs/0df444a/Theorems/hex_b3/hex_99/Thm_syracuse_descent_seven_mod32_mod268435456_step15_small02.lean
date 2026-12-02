-- Prove2me | Theorems.hex_b3.hex_99.Thm_syracuse_descent_seven_mod32_mod268435456_step15_small02
-- name    : syracuse_descent_seven_mod32_mod268435456_step15_small02
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:35:01.366059+00:00
-- url     : https://prove2.me/theorems/b39928e3-31e8-5fed-8846-4813a057c045
-- title:
--   Syracuse 15-step descent on small chunk 2 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in small chunk 2 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_21.hex_0d.Def_syracuseSevenMod32New28Step14Small02Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_step15_small02 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Small02Classes) :
    syracuseStep^[15] n < n := by sorry
