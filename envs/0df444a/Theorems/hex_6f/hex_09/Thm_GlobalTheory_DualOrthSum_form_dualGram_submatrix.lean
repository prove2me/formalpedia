-- Prove2me | Theorems.hex_6f.hex_09.Thm_GlobalTheory_DualOrthSum_form_dualGram_submatrix
-- name    : GlobalTheory.DualOrthSum.form_dualGram_submatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:00.26717+00:00
-- url     : https://prove2.me/theorems/6f09fdab-4668-53ae-8380-739fe17bf218
-- title:
--   Dual Orth Sum: form dual Gram submatrix
-- statement:
--   The Dual Orth Sum construction uses the form dual Gram submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProductOrthogonalSum.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProductOrthogonalSum.lean#L25-L30

import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_73.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProductOrthogonalSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
open Matrix
open GlobalTheory GlobalTheory.DualOrthSum
open GlobalTheory.HermFrame

theorem GlobalTheory.DualOrthSum.form_dualGram_submatrix {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (e : m ≃ n) (H : Matrix n n ℂ) (u w : n → ℂ) :
    form (dualGram (H.submatrix e e)) (u ∘ e) (w ∘ e) = form (dualGram H) u w := by sorry
