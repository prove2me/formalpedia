-- Prove2me | Theorems.hex_9b.hex_92.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk807
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk807
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:07.246076+00:00
-- url     : https://prove2.me/theorems/9b92ef90-ee8d-5b72-b043-e0c9f495da30
-- title:
--   Syracuse 15-step descent, wave 76 chunk 807 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 807 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_16.hex_ba.Def_syracuseSevenMod32New32Step18Wave76Chunk807Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk807 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk807Classes) :
    syracuseStep^[19] n < n := by sorry
