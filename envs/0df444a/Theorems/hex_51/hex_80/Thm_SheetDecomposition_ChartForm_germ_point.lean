-- Prove2me | Theorems.hex_51.hex_80.Thm_SheetDecomposition_ChartForm_germ_point
-- name    : SheetDecomposition.ChartForm.germ_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:27:26.566262+00:00
-- url     : https://prove2.me/theorems/5180fde3-ce1e-5514-9648-d06030560c74
-- title:
--   Chart Form: germ point
-- statement:
--   The Chart Form construction uses the germ point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ChartMeetsPoint.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ChartMeetsPoint.lean#L12-L19

import Definitions.hex_e0.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsForm
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.ChartForm
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
set_option backward.isDefEq.respectTransparency false

theorem SheetDecomposition.ChartForm.germ_point {V : X.Opens} (hV : IsAffineOpen V) {R : CommRingCat} [IsLocalRing R] (φ : Γ(X, V) ⟶ R)
    (h : (Spec.map φ ≫ hV.fromSpec) (IsLocalRing.closedPoint R) ∈ V) :
    X.presheaf.germ V _ h ≫ Scheme.stalkClosedPointTo (Spec.map φ ≫ hV.fromSpec) = φ := by sorry
