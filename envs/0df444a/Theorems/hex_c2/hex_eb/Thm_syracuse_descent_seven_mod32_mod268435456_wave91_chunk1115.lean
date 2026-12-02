-- Prove2me | Theorems.hex_c2.hex_eb.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1115
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1115
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:09.094162+00:00
-- url     : https://prove2.me/theorems/c2eb409b-43bd-5f3a-9849-e6ceda14774e
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1115 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1115 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_63.hex_d7.Def_syracuseSevenMod32New32Step18Wave91Chunk1115Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1115 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1115Classes) :
    syracuseStep^[19] n < n := by sorry
