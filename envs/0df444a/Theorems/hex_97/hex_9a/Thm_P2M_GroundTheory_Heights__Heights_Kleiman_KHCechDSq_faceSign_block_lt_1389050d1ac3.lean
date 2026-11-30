-- Prove2me | Theorems.hex_97.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_block_lt_1389050d1ac3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_block_lt_1389050d1ac3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:30:21.962131+00:00
-- url     : https://prove2.me/theorems/979a0246-002c-4a2f-ab16-e1ab97669f74
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech DSq face Sign block lt 1389050d1ac3: P2 M Ground Theory Heights  Heights Kleiman KHCech DSq face Sign block lt 1389050d1ac3
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech DSq face Sign block lt 1389050d1ac3 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech DSq face Sign block lt 1389050d1ac3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L83-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L83-L97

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_block_lt_1389050d1ac3 (I : ∀ k, Finset (ι k)) {k k' : K} (hk : k < k') {i : ι k} (i' : ι k')
    (hi : i ∈ I k) (h2 : 2 ≤ (I k).card) :
    KH.faceSign I k' i' = -KH.faceSign (rem I ⟨k, i⟩) k' i' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechDSq».«faceSign_block_lt» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_block_lt_1389050d1ac3
