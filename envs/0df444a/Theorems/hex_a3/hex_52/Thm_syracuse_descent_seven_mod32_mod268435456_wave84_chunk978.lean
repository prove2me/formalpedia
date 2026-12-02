-- Prove2me | Theorems.hex_a3.hex_52.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk978
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk978
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:35.54373+00:00
-- url     : https://prove2.me/theorems/a352cbe3-4fb1-5f35-955b-02a57fe1a4e9
-- title:
--   Syracuse 15-step descent, wave 84 chunk 978 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 978 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_aa.Def_syracuseSevenMod32New32Step18Wave84Chunk978Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk978 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk978Classes) :
    syracuseStep^[19] n < n := by sorry
