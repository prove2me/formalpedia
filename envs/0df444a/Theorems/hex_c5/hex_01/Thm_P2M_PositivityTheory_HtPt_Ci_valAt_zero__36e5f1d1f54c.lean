-- Prove2me | Theorems.hex_c5.hex_01.Thm_P2M_PositivityTheory_HtPt_Ci_valAt_zero__36e5f1d1f54c
-- name    : P2M_PositivityTheory_HtPt_Ci_valAt_zero__36e5f1d1f54c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:16:58.274351+00:00
-- url     : https://prove2.me/theorems/c501adaa-a490-5f63-9991-53aa58e9e264
-- title:
--   P2 M Positivity Theory Ht Pt Ci val At zero  36e5f1d1f54c: P2 M Positivity Theory Ht Pt Ci val At zero  36e5f1d1f54c
-- statement:
--   The P2 M Positivity Theory Ht Pt Ci val At zero  36e5f1d1f54c construction uses the P2 M Positivity Theory Ht Pt Ci val At zero  36e5f1d1f54c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CiGrDeg.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CiGrDeg.lean#L21-L23

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_1d.hex_80.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiEigVal
import Definitions.hex_aa.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiGrAlg
import Definitions.hex_9d.hex_84.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiGrDeg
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

theorem P2M_PositivityTheory_HtPt_Ci_valAt_zero__36e5f1d1f54c {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
    (h : genPt ξ ⤳ centre z) : ValAt ξ z 0 0 := by sorry

alias «PositivityTheory».«HtPt».«Ci».«valAt_zero'» := P2M_PositivityTheory_HtPt_Ci_valAt_zero__36e5f1d1f54c
