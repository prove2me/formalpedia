-- Prove2me | Theorems.hex_86.hex_20.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk599
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk599
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:22.263924+00:00
-- url     : https://prove2.me/theorems/86203fb3-c757-5feb-a5f1-fa8c0b0aa512
-- title:
--   Syracuse 15-step descent, wave 65 chunk 599 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 599 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_72.hex_fa.Def_syracuseSevenMod32New32Step18Wave65Chunk599Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk599 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk599Classes) :
    syracuseStep^[19] n < n := by sorry
