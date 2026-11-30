-- Prove2me | Theorems.hex_61.hex_b9.Thm_P2M_GlobalTheory_Ex_UnitVal_valF_appLE__074d436c3d7d
-- name    : P2M_GlobalTheory_Ex_UnitVal_valF_appLE__074d436c3d7d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:12:02.502641+00:00
-- url     : https://prove2.me/theorems/61b942da-4404-591e-afe2-9cf635060089
-- title:
--   P2 M Global Theory Ex Unit Val val F app LE  074d436c3d7d: P2 M Global Theory Ex Unit Val val F app LE  074d436c3d7d
-- statement:
--   The P2 M Global Theory Ex Unit Val val F app LE  074d436c3d7d construction uses the P2 M Global Theory Ex Unit Val val F app LE  074d436c3d7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IntegralGaugeValuesAreValuationUnits.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IntegralGaugeValuesAreValuationUnits.lean#L15-L19

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_de.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralGaugeValuesAreValuationUnits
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
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnitVal
variable {C : Type} [Field C] {X Y : Scheme.{0}}

theorem P2M_GlobalTheory_Ex_UnitVal_valF_appLE__074d436c3d7d {F : Type} [Field F] {x : Sp F ⟶ X} {U : X.Opens} (f : X ⟶ Y) (W : Y.Opens) (e : U ≤ f ⁻¹ᵁ W)
    (h : ⊤ ≤ x ⁻¹ᵁ U) (a : Γ(Y, W)) : valF x U ((f.appLE W U e).hom a) = valF (x ≫ f) W a := by sorry

alias «GlobalTheory».«Ex».«UnitVal».«valF_appLE'» := P2M_GlobalTheory_Ex_UnitVal_valF_appLE__074d436c3d7d
