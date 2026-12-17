-- Prove2me | Theorems.hex_5b.hex_86.Thm_GlobalTheory_T_abVar_surjective_iff_ptMap_surjective
-- name    : GlobalTheory.T.abVar_surjective_iff_ptMap_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:44:56.69576+00:00
-- url     : https://prove2.me/theorems/5b86be9f-22e6-5d4e-b4f7-6a6d1502f73b
-- title:
--   T: ab Var surjective iff pt Map surjective
-- statement:
--   The T construction uses the ab Var surjective iff pt Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveIffPtMapSurjectiveStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveIffPtMapSurjectiveStatement.lean#L10-L11

import Mathlib
import Definitions.hex_37.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveIffPtMapSurjective
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_00.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveIffPtMapSurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abVar_surjective_iff_ptMap_surjective : ∀ (K : Type) [Field K] (A B : AbVar K) (p : A ⟶ B), Surjective p.hom.left ↔ Function.Surjective (ptMap p) := by sorry
