-- Prove2me | Theorems.hex_6d.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cellRes_comp_0bf28edce33f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cellRes_comp_0bf28edce33f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:30:12.513127+00:00
-- url     : https://prove2.me/theorems/6d67b4cd-0aa9-48d2-a6f8-cd10ea031b71
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech DSq cell Res comp 0bf28edce33f: P2 M Ground Theory Heights  Heights Kleiman KHCech DSq cell Res comp 0bf28edce33f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech DSq cell Res comp 0bf28edce33f construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech DSq cell Res comp 0bf28edce33f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L73-L81

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cellRes_comp_0bf28edce33f (S : Type) [CommRing S] (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M]
    {J' J I : ∀ k, Finset (ι k)} (h₁ : ∀ l, J' l ⊆ J l) (h₂ : ∀ l, J l ⊆ I l)
    (x : LocalizedModule (KH.cellMon S J') M) :
    KH.cellRes S M J I (KH.cellRes S M J' J x) = KH.cellRes S M J' I x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechDSq».«cellRes_comp» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cellRes_comp_0bf28edce33f
