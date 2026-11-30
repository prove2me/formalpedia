-- Prove2me | Theorems.hex_a0.hex_95.Thm_PositivityTheory_Xgf_TwoTangentVectors_preimage_open_eq_top_of_closed_point
-- name    : PositivityTheory.Xgf.TwoTangentVectors.preimage_open_eq_top_of_closed_point
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:59:12.952907+00:00
-- url     : https://prove2.me/theorems/a095eead-5a0d-4512-85f1-1ce180483060
-- title:
--   Two Tangent Vectors: preimage open eq top of closed point
-- statement:
--   The Two Tangent Vectors construction uses the preimage open eq top of closed point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GDerivLin.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GDerivLin.lean#L20-L22

import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
import Definitions.hex_d0.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartX
import Definitions.hex_0a.hex_2a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GDerivLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.TwoTangentVectors
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)

theorem PositivityTheory.Xgf.TwoTangentVectors.preimage_open_eq_top_of_closed_point {Y : Scheme.{0}} (F : Spec (CommRingCat.of D2) ⟶ Y) (U : Y.Opens)
    (hc : IsLocalRing.closedPoint D2 ∈ F ⁻¹ᵁ U) : ⊤ ≤ F ⁻¹ᵁ U := by sorry
