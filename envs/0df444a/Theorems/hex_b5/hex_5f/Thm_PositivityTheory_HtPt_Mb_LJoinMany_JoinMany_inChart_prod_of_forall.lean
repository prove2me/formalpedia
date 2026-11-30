-- Prove2me | Theorems.hex_b5.hex_5f.Thm_PositivityTheory_HtPt_Mb_LJoinMany_JoinMany_inChart_prod_of_forall
-- name    : PositivityTheory.HtPt.Mb.LJoinMany.JoinMany.inChart_prod_of_forall
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:00:33.820679+00:00
-- url     : https://prove2.me/theorems/b55f9499-61bc-5ae7-acb1-3038fe2fd11d
-- title:
--   Join Many: in Chart prod of forall
-- statement:
--   The Join Many construction uses the in Chart prod of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MbLJoinMany.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MbLJoinMany.lean#L16-L21

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_20.hex_ba.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_InChartOfMemCtrSet
import Definitions.hex_a4.hex_6b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLJoinExists
import Definitions.hex_30.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLJoinIso
import Definitions.hex_a1.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLJoinMany
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LJoinMany PositivityTheory.HtPt.Mb.LJoinMany.JoinMany
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
  {A : Type} [Fintype A] {κa : A → Type} (w : ∀ a, κa a → Ω)

theorem PositivityTheory.HtPt.Mb.LJoinMany.JoinMany.inChart_prod_of_forall (p : Cpt ξ) (h : ∀ a, ∃ l, InChart ξ (w a) l p) :
    ∃ c, InChart ξ (fun c : (∀ a, κa a) => ∏ a, w a (c a)) c p := by sorry
