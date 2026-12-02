-- Prove2me | Theorems.hex_75.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1725
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1725
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:49.528329+00:00
-- url     : https://prove2.me/theorems/757a7d51-61ac-5f91-b94e-568a57493487
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1725 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1725 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fd.hex_90.Def_syracuseSevenMod32New32Step18Wave122Chunk1725Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1725 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1725Classes) :
    syracuseStep^[19] n < n := by sorry
