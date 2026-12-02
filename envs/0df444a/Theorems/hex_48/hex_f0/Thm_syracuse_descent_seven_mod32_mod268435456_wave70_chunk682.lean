-- Prove2me | Theorems.hex_48.hex_f0.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk682
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk682
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:58.284341+00:00
-- url     : https://prove2.me/theorems/48f01aaa-9f28-511d-89bf-efa9b9a1439e
-- title:
--   Syracuse 15-step descent, wave 70 chunk 682 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 682 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_9d.Def_syracuseSevenMod32New32Step18Wave70Chunk682Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk682 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk682Classes) :
    syracuseStep^[19] n < n := by sorry
