-- Prove2me | Theorems.hex_9a.hex_f7.Thm_PositivityTheory_HtPt_Ci_span_values
-- name    : PositivityTheory.HtPt.Ci.span_values
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:05:33.576718+00:00
-- url     : https://prove2.me/theorems/9af7d0dd-6c37-5a68-9065-70c4174e196b
-- title:
--   Ci: span values
-- statement:
--   The Ci construction uses the span values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CiEigVal.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CiEigVal.lean#L21-L37

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitActionStatement
import Definitions.hex_43.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_LieValAtBase
import Definitions.hex_92.hex_58.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EigFrob
import Definitions.hex_1d.hex_80.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiEigVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {G : Over X} [GrpObj G]
  {V : Type} [AddCommGroup V] [Module Ω V]

theorem PositivityTheory.HtPt.Ci.span_values [IsCommMonObj G] (hξ : IsCptGen ξ) (hs : Smooth G.hom) (M : LieModel G ξ V) {R : Type}
    [CommRing R] [IsLocalRing R] (z : Spec (CommRingCat.of R) ⟶ X) (h : genPt ξ ⤳ centre z) {ER : Type}
    [AddCommGroup ER] [Module R ER] (MR : LieModel G z ER) :
    Submodule.span R {v | ∃ e, M.ValAt z e (MR.pt v)} = ⊤ := by sorry
