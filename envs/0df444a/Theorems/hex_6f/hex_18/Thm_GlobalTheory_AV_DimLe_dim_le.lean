-- Prove2me | Theorems.hex_6f.hex_18.Thm_GlobalTheory_AV_DimLe_dim_le
-- name    : GlobalTheory.AV.DimLe.dim_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:09:24.697227+00:00
-- url     : https://prove2.me/theorems/6f18a5c2-0cf8-53fe-a0d9-7b97eb87309d
-- title:
--   Dim Le: dim le
-- statement:
--   The Dim Le construction uses the dim le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyDimLeOfFiniteAndOfSurjective.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyDimLeOfFiniteAndOfSurjective.lean#L50-L67

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_8b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqDimStatement
import Definitions.hex_00.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFibreAndEqOfSpecializesOfIsFinite
import Definitions.hex_c3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreDimensionLe
import Definitions.hex_b1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDimLeOfFiniteAndOfSurjective
import Theorems.hex_d4.hex_90.Thm_GlobalTheory_FewZeros_dim_le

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
set_option autoImplicit false
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.DimLe

theorem GlobalTheory.AV.DimLe.dim_le : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B),
    (IsFinite f.hom.left → A.dim ≤ B.dim) ∧ (Surjective f.hom.left → B.dim ≤ A.dim) := by sorry
