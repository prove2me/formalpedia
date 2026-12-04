-- Prove2me | Theorems.hex_9a.hex_8d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CuspidalNoRadicalFixed_containsTypes_finRes
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed.containsTypes_finRes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:00:01.423603+00:00
-- url     : https://prove2.me/theorems/9a8d9f75-a8ff-5bfb-8b41-2472b91568e9
-- title:
--   Cuspidal No Radical Fixed: contains Types fin Res
-- statement:
--   The Cuspidal No Radical Fixed construction uses the contains Types fin Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/CuspidalNoRadicalFixed.lean#L90-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/CuspidalNoRadicalFixed.lean#L90-L101

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Cusp GlobalTheory.AutMult
open GlobalTheory.Orb (TypeDataG CcGA ResF)
open GlobalTheory.PRep (IsAdmissible fixed)
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed.containsTypes_finRes {H X W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GfC V) W}
    {δ : GinfC V →* (X →L[ℂ] X)} {π : GA D V →* (H →L[ℂ] H)} {U : Submodule ℂ H} (h : IsCopyFinInf V σ δ π U)
    {T : TypeDataG V} (hT : ContainsTypes T σ) : ContainsTypes T (finRes π) := by sorry
