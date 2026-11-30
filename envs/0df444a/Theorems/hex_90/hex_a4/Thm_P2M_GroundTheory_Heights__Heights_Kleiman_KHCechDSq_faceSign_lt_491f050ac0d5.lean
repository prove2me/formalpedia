-- Prove2me | Theorems.hex_90.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_lt_491f050ac0d5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_lt_491f050ac0d5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:29:22.429971+00:00
-- url     : https://prove2.me/theorems/90a4a28e-f3f2-57cd-82dc-521665b198e9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech DSq face Sign lt 491f050ac0d5: P2 M Ground Theory Heights  Heights Kleiman KHCech DSq face Sign lt 491f050ac0d5
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech DSq face Sign lt 491f050ac0d5 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech DSq face Sign lt 491f050ac0d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L105-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L105-L115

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_lt_491f050ac0d5 (I : ∀ k, Finset (ι k)) {k : K} {i i' : ι k} (h : i < i') (hi : i ∈ I k) :
    KH.faceSign I k i' = -KH.faceSign (rem I ⟨k, i⟩) k i' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechDSq».«faceSign_lt» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_lt_491f050ac0d5
