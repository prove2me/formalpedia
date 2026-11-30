-- Prove2me | Theorems.hex_51.hex_95.Thm_P2M_GlobalTheory_Ex_UnitNorm_valF_appLE__b3806e2d40ba
-- name    : P2M_GlobalTheory_Ex_UnitNorm_valF_appLE__b3806e2d40ba
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:12:51.226222+00:00
-- url     : https://prove2.me/theorems/5195d65d-441f-5b9f-b52c-8c7f9a569abc
-- title:
--   P2 M Global Theory Ex Unit Norm val F app LE  b3806e2d40ba: P2 M Global Theory Ex Unit Norm val F app LE  b3806e2d40ba
-- statement:
--   The P2 M Global Theory Ex Unit Norm val F app LE  b3806e2d40ba construction uses the P2 M Global Theory Ex Unit Norm val F app LE  b3806e2d40ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormValFUnit.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormValFUnit.lean#L16-L20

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
variable {C : Type} [NormedField C] {X Y : Scheme.{0}}

theorem P2M_GlobalTheory_Ex_UnitNorm_valF_appLE__b3806e2d40ba {F : Type} [Field F] {x : Sp F ⟶ X} {U : X.Opens} (f : X ⟶ Y) (W : Y.Opens) (e : U ≤ f ⁻¹ᵁ W)
    (h : ⊤ ≤ x ⁻¹ᵁ U) (a : Γ(Y, W)) : valF x U ((f.appLE W U e).hom a) = valF (x ≫ f) W a := by sorry

alias «GlobalTheory».«Ex».«UnitNorm».«valF_appLE'» := P2M_GlobalTheory_Ex_UnitNorm_valF_appLE__b3806e2d40ba
