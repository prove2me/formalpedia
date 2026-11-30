-- Prove2me | Theorems.hex_96.hex_9a.Thm_PositivityTheory_Xgf_TwoTangentVectors_epsPart_mul
-- name    : PositivityTheory.Xgf.TwoTangentVectors.epsPart_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:59:30.747128+00:00
-- url     : https://prove2.me/theorems/969a8364-4175-427a-86fc-d322aeac6e2c
-- title:
--   Two Tangent Vectors: eps Part mul
-- statement:
--   The Two Tangent Vectors construction uses the eps Part mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GDerivLin.lean#L35-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GDerivLin.lean#L35-L55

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

theorem PositivityTheory.Xgf.TwoTangentVectors.epsPart_mul {v v' : epsAt x ⟶ G} (hv : IsTanAt G x v) (hv' : IsTanAt G x v') (U : G.left.Opens)
    (h : ⊤ ≤ (v * v').left ⁻¹ᵁ U) (h1 : ⊤ ≤ v.left ⁻¹ᵁ U) (h2 : ⊤ ≤ v'.left ⁻¹ᵁ U) (f : Γ(G.left, U)) :
    epsPart (v * v').left U h f = epsPart v.left U h1 f + epsPart v'.left U h2 f := by sorry
