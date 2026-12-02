-- Prove2me | Theorems.hex_a5.hex_7b.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk80
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk80
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:52.491635+00:00
-- url     : https://prove2.me/theorems/a57bc1b1-c398-53b1-81f8-6c44da11577c
-- title:
--   Syracuse 15-step descent, wave 39 chunk 80 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 80 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a2.hex_9b.Def_syracuseSevenMod32New32Step18Wave39Chunk80Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk80 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk80Classes) :
    syracuseStep^[19] n < n := by sorry
