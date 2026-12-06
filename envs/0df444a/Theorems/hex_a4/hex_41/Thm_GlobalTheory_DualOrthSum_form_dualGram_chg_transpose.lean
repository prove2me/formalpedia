-- Prove2me | Theorems.hex_a4.hex_41.Thm_GlobalTheory_DualOrthSum_form_dualGram_chg_transpose
-- name    : GlobalTheory.DualOrthSum.form_dualGram_chg_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:00.291041+00:00
-- url     : https://prove2.me/theorems/a441f22a-d91a-5c68-84e7-d2be54d0151a
-- title:
--   Dual Orth Sum: form dual Gram chg transpose
-- statement:
--   The Dual Orth Sum construction uses the form dual Gram chg transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProductOrthogonalSum.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProductOrthogonalSum.lean#L32-L37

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

theorem GlobalTheory.DualOrthSum.form_dualGram_chg_transpose {n : Type} [Fintype n] [DecidableEq n] {N : Matrix n n ℂ}
    (hN : IsUnit N.det) (D : Matrix n n ℂ) (x y : n → ℂ) :
    form (dualGram (chg N D)) (Nᵀ *ᵥ x) (Nᵀ *ᵥ y) = form (dualGram D) x y := by sorry
