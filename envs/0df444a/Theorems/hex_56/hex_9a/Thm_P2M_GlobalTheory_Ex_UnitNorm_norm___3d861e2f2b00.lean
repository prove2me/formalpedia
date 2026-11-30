-- Prove2me | Theorems.hex_56.hex_9a.Thm_P2M_GlobalTheory_Ex_UnitNorm_norm___3d861e2f2b00
-- name    : P2M_GlobalTheory_Ex_UnitNorm_norm___3d861e2f2b00
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:10:20.869738+00:00
-- url     : https://prove2.me/theorems/569a8d3c-5ec8-5850-b994-22a2d24bafba
-- title:
--   P2 M Global Theory Ex Unit Norm norm   3d861e2f2b00: P2 M Global Theory Ex Unit Norm norm   3d861e2f2b00
-- statement:
--   The P2 M Global Theory Ex Unit Norm norm   3d861e2f2b00 construction uses the P2 M Global Theory Ex Unit Norm norm   3d861e2f2b00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormValFUnit.lean#L140-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormValFUnit.lean#L140-L147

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

theorem P2M_GlobalTheory_Ex_UnitNorm_norm___3d861e2f2b00 (hS : ∀ x, x ∈ S ↔ ‖x‖ ≤ 1) (hν : ν.Integral S) (hs : spMap S.subtype ≫ s = (TF (R := R) C).hom)
    (x : N.A) : ‖(N.σ x : C)‖ = 1 := by sorry

alias «GlobalTheory».«Ex».«UnitNorm».«norm_σ» := P2M_GlobalTheory_Ex_UnitNorm_norm___3d861e2f2b00
