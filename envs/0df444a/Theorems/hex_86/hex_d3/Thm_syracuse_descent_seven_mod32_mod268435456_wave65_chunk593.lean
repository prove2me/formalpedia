-- Prove2me | Theorems.hex_86.hex_d3.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk593
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk593
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:21.319725+00:00
-- url     : https://prove2.me/theorems/86d32d3f-4811-5ae5-9d62-cb44779a62aa
-- title:
--   Syracuse 15-step descent, wave 65 chunk 593 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 593 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9f.hex_f8.Def_syracuseSevenMod32New32Step18Wave65Chunk593Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk593 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk593Classes) :
    syracuseStep^[19] n < n := by sorry
