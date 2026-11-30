-- Prove2me | Theorems.hex_c7.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pointConeMap_liftPairForm_d66de73c826c
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_pointConeMap_liftPairForm_d66de73c826c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:55:36.567892+00:00
-- url     : https://prove2.me/theorems/c787d5ff-beed-5308-81d9-2882445f78be
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR point Cone Map lift Pair Form d66de73c826c: P2 M Ground Theory Heights  Heights Numbers DVR point Cone Map lift Pair Form d66de73c826c
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR point Cone Map lift Pair Form d66de73c826c construction uses the P2 M Ground Theory Heights  Heights Numbers DVR point Cone Map lift Pair Form d66de73c826c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L56-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L56-L69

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_pointConeMap_liftPairForm_d66de73c826c {y : (Σ k, ι k) → Ω} {pt : (Σ o, bundleIdx (bundleIdx ι M) M' o) → Φ}
    (hpt : ∀ p : Σ k, ι k, pt ⟨some (some p.1), p.2⟩ = algebraMap Ω Φ (y p)) (f : MRing ι O) :
    pointConeMap O pt (liftPairForm M M' f) =
      rename (fun k : K => some (some k)) (MvPolynomial.map (algebraMap Ω Φ) (pointConeMap O y f)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«pointConeMap_liftPairForm» := P2M_GroundTheory_Heights__Heights_NumbersDVR_pointConeMap_liftPairForm_d66de73c826c
