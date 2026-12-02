-- Prove2me | Theorems.hex_a4.hex_43.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk271
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk271
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:28.226161+00:00
-- url     : https://prove2.me/theorems/a443060b-4a8f-5a16-8038-7415db0d9a15
-- title:
--   Syracuse 15-step descent, wave 49 chunk 271 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 271 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4d.hex_af.Def_syracuseSevenMod32New32Step18Wave49Chunk271Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk271 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk271Classes) :
    syracuseStep^[19] n < n := by sorry
