-- Prove2me | Theorems.hex_72.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_liftPairForm_a132cef7b8e7
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_liftPairForm_a132cef7b8e7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:53:32.786607+00:00
-- url     : https://prove2.me/theorems/726fc8c7-b5bc-5ed8-b7b4-003c25ba4f45
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR aeval lift Pair Form a132cef7b8e7: P2 M Ground Theory Heights  Heights Numbers DVR aeval lift Pair Form a132cef7b8e7
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR aeval lift Pair Form a132cef7b8e7 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR aeval lift Pair Form a132cef7b8e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L41-L47

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} {ι : K → Type} {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {M M' : ℕ} {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_liftPairForm_a132cef7b8e7 {y : (Σ k, ι k) → Ω} {pt : (Σ o, bundleIdx (bundleIdx ι M) M' o) → Φ}
    (hpt : ∀ p : Σ k, ι k, pt ⟨some (some p.1), p.2⟩ = algebraMap Ω Φ (y p)) (f : MRing ι O) :
    aeval pt (liftPairForm M M' f) = algebraMap Ω Φ (aeval y f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«aeval_liftPairForm» := P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_liftPairForm_a132cef7b8e7
