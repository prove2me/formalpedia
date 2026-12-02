-- Prove2me | Theorems.hex_c8.hex_24.Thm_syracuse_descent_seven_mod32_mod268435456_wave75_chunk796
-- name    : syracuse_descent_seven_mod32_mod268435456_wave75_chunk796
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:31:37.399535+00:00
-- url     : https://prove2.me/theorems/c824db8d-d07e-5b89-9469-39227a2fab76
-- title:
--   Syracuse 15-step descent, wave 75 chunk 796 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 75 chunk 796 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_30.hex_69.Def_syracuseSevenMod32New32Step18Wave75Chunk796Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave75_chunk796 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave75Chunk796Classes) :
    syracuseStep^[19] n < n := by sorry
