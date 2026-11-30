-- Prove2me | Theorems.hex_d0.hex_95.Thm_BKAR_Forest_interpWithFill_of_mem
-- name    : BKAR.Forest.interpWithFill_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T08:18:28.991113+00:00
-- url     : https://prove2.me/theorems/d09567dc-55e2-5bde-a4a8-f9e2f6eb2d95
-- title:
--   Forest: interp With Fill of mem
-- statement:
--   The Forest construction uses the interp With Fill of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/BKARForestFormula/blob/a07f44a534240fe6339558951dd78a19e4ef7c51/BKAR/Interpolation.lean#L165-L169
-- source:
--   https://github.com/scottnarmstrong/BKARForestFormula/blob/a07f44a534240fe6339558951dd78a19e4ef7c51/BKAR/Interpolation.lean#L165-L169

import Mathlib.Data.Real.Basic
import Definitions.hex_35.hex_8b.Def_BKAR_Forest
import Definitions.hex_a2.hex_5d.Def_BKAR_Interpolation
set_option autoImplicit false
open BKAR
variable {V : Type*} [DecidableEq V]
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem BKAR.Forest.interpWithFill_of_mem (F : Forest V) (u : F.EdgeParam → ℝ)
    (t : ℝ) {e : Edge V} (he : e ∈ F.edges) :
    F.interpWithFill u t e = u ⟨e, he⟩ := by sorry
