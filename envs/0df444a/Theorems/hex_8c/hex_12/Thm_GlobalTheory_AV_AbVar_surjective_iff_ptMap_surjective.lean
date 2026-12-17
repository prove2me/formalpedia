-- Prove2me | Theorems.hex_8c.hex_12.Thm_GlobalTheory_AV_AbVar_surjective_iff_ptMap_surjective
-- name    : GlobalTheory.AV.AbVar.surjective_iff_ptMap_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:16:11.855145+00:00
-- url     : https://prove2.me/theorems/8c128729-b168-56bd-abef-0ab4259728c4
-- title:
--   Ab Var: surjective iff pt Map surjective
-- statement:
--   The Ab Var construction uses the surjective iff pt Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveIffPtMapSurjective.lean#L12-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveIffPtMapSurjective.lean#L12-L70

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_04.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicPointLiftsFiniteType
import Definitions.hex_37.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveIffPtMapSurjective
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
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.surjective_iff_ptMap_surjective : ∀ (K : Type) [Field K] (A B : AbVar K) (p : A ⟶ B),
    Surjective p.hom.left ↔ Function.Surjective (ptMap p) := by sorry
