-- Prove2me | Theorems.hex_6d.hex_10.Thm_P2M_GlobalTheory_Ex_UnitNorm_norm___c51aa84f8306
-- name    : P2M_GlobalTheory_Ex_UnitNorm_norm___c51aa84f8306
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:12:02.581181+00:00
-- url     : https://prove2.me/theorems/6d1001f4-13bf-5552-8609-194c4f3390ba
-- title:
--   P2 M Global Theory Ex Unit Norm norm   c51aa84f8306: P2 M Global Theory Ex Unit Norm norm   c51aa84f8306
-- statement:
--   The P2 M Global Theory Ex Unit Norm norm   c51aa84f8306 construction uses the P2 M Global Theory Ex Unit Norm norm   c51aa84f8306 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormValFUnit.lean#L129-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormValFUnit.lean#L129-L138

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_1b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormValFUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnitNorm
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {C : Type} [NormedField C] [Algebra (FractionRing R) C]
  {N : NumD C} {ν : NumOf D C N} {S : ValuationSubring C} {s : Sp S ⟶ Sp R}

theorem P2M_GlobalTheory_Ex_UnitNorm_norm___c51aa84f8306 (hS : ∀ x, x ∈ S ↔ ‖x‖ ≤ 1) (hν : ν.Integral S) (hs : spMap S.subtype ≫ s = (TF (R := R) C).hom)
    (x y u : N.A) : ‖(N.θ x y u : C)‖ = 1 := by sorry

alias «GlobalTheory».«Ex».«UnitNorm».«norm_θ» := P2M_GlobalTheory_Ex_UnitNorm_norm___c51aa84f8306
