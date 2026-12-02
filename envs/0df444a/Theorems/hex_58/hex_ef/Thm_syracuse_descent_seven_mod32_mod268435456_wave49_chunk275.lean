-- Prove2me | Theorems.hex_58.hex_ef.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk275
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk275
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:28.749153+00:00
-- url     : https://prove2.me/theorems/58ef62e4-0904-5bae-8c6e-d415785dd434
-- title:
--   Syracuse 15-step descent, wave 49 chunk 275 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 275 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_69.hex_6d.Def_syracuseSevenMod32New32Step18Wave49Chunk275Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk275 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk275Classes) :
    syracuseStep^[19] n < n := by sorry
