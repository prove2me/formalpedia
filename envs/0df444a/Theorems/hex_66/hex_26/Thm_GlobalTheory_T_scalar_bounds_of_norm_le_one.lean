-- Prove2me | Theorems.hex_66.hex_26.Thm_GlobalTheory_T_scalar_bounds_of_norm_le_one
-- name    : GlobalTheory.T.scalar_bounds_of_norm_le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:36:29.15751+00:00
-- url     : https://prove2.me/theorems/6626a7e5-abc8-4586-867e-74a53fdcdfc8
-- title:
--   T: scalar bounds of norm le one
-- statement:
--   The T construction uses the scalar bounds of norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarBoundsOfNormLeOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarBoundsOfNormLeOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_53.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarBoundsOfNormLeOne
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_57.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarBoundsOfNormLeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.scalar_bounds_of_norm_le_one : ∀ {X : Type} [TopologicalSpace X] {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X), (∀ i y, normSec (L i) (s i) y ≤ 1) → (∀ y, y ∉ ⋃ i, D i → ∀ i, normSec (L i) (s i) y ≠ 0) → ScalarBounds L s D := by sorry
