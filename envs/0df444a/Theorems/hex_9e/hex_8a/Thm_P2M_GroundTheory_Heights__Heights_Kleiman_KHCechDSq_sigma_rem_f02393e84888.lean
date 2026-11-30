-- Prove2me | Theorems.hex_9e.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_sigma_rem_f02393e84888
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_sigma_rem_f02393e84888
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:17:16.144486+00:00
-- url     : https://prove2.me/theorems/9e8a3cb3-dd7a-53a9-bdb1-08a459933c4d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech DSq sigma rem f02393e84888: P2 M Ground Theory Heights  Heights Kleiman KHCech DSq sigma rem f02393e84888
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech DSq sigma rem f02393e84888 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech DSq sigma rem f02393e84888 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L53-L56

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_sigma_rem_f02393e84888 (I : ∀ k, Finset (ι k)) (p : Σ k, ι k) :
    Finset.univ.sigma (rem I p) = (Finset.univ.sigma I).erase p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechDSq».«sigma_rem» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_sigma_rem_f02393e84888
