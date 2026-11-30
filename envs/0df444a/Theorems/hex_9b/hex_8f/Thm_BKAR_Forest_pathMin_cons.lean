-- Prove2me | Theorems.hex_9b.hex_8f.Thm_BKAR_Forest_pathMin_cons
-- name    : BKAR.Forest.pathMin_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T08:15:14.138869+00:00
-- url     : https://prove2.me/theorems/9b8f365d-d66e-5c16-b8d0-9184ad5d545b
-- title:
--   Forest: path Min cons
-- statement:
--   The Forest construction uses the path Min cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/BKARForestFormula/blob/a07f44a534240fe6339558951dd78a19e4ef7c51/BKAR/Interpolation.lean#L86-L89
-- source:
--   https://github.com/scottnarmstrong/BKARForestFormula/blob/a07f44a534240fe6339558951dd78a19e4ef7c51/BKAR/Interpolation.lean#L86-L89

import Mathlib.Data.Real.Basic
import Definitions.hex_35.hex_8b.Def_BKAR_Forest
import Definitions.hex_a2.hex_5d.Def_BKAR_Interpolation
set_option autoImplicit false
open BKAR
variable {V : Type*} [DecidableEq V]
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem BKAR.Forest.pathMin_cons (F : Forest V) (u : F.EdgeParam → ℝ)
    (e : Edge V) (γ : List (Edge V)) :
    F.pathMin u (e :: γ) = F.pathMinAux u (F.paramValue u e) γ := by sorry

attribute [defeq] BKAR.Forest.pathMin_cons
