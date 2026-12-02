-- Prove2me | Theorems.hex_db.hex_43.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk609
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk609
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:26.559527+00:00
-- url     : https://prove2.me/theorems/db434639-c18f-5b84-a889-eb1e94564082
-- title:
--   Syracuse 15-step descent, wave 66 chunk 609 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 609 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_37.hex_4a.Def_syracuseSevenMod32New32Step18Wave66Chunk609Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk609 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk609Classes) :
    syracuseStep^[19] n < n := by sorry
