-- Prove2me | Theorems.hex_b5.hex_db.Thm_PositivityTheory_HtPt_Mb_LCentreUnique_Centre_Sep_unitAt_iff_of_dominated
-- name    : PositivityTheory.HtPt.Mb.LCentreUnique.Centre.Sep.unitAt_iff_of_dominated
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:43:38.993464+00:00
-- url     : https://prove2.me/theorems/b5dbcc09-07fb-47ad-97b8-261468e6cfb7
-- title:
--   Sep: unit At iff of dominated
-- statement:
--   The Sep construction uses the unit At iff of dominated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MbLCentreUnique.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MbLCentreUnique.lean#L33-L39

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_16.hex_eb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentreUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LCentreUnique PositivityTheory.HtPt.Mb.LCentreUnique.Centre PositivityTheory.HtPt.Mb.LCentreUnique.Centre.Sep
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField

theorem PositivityTheory.HtPt.Mb.LCentreUnique.Centre.Sep.unitAt_iff_of_dominated {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
    {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {i : Ω →+* Ω'} {p' : Cpt ξ'} {q : Cpt ξ}
    (h : (∀ a ∈ regAt ξ q, i a ∈ regAt ξ' p') ∧ ∀ a ∈ regAt ξ q, unitAt ξ' p' (i a) → unitAt ξ q a)
    {a : Ω} (ha : a ∈ regAt ξ q) : unitAt ξ q a ↔ unitAt ξ' p' (i a) := by sorry
