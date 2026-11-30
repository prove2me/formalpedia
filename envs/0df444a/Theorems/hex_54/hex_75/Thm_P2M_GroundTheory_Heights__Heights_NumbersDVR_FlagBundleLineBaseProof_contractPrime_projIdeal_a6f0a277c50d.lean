-- Prove2me | Theorems.hex_54.hex_75.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_contractPrime_projIdeal_a6f0a277c50d
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_contractPrime_projIdeal_a6f0a277c50d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:36:31.079764+00:00
-- url     : https://prove2.me/theorems/547529ad-5259-560e-87dd-c389b39663a8
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof contract Prime proj Ideal a6f0a277c50d: P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof contract
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof contract Prime proj Ideal a6f0a277c50d construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Bundle Line Base Proof contract Prime proj Ideal a6f0a277c50d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PFlagBundleLineBase.lean#L43-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PFlagBundleLineBase.lean#L43-L67

import Mathlib
import Definitions.hex_e4.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagBundle
import Definitions.hex_d8.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagLineSection
import Definitions.hex_dc.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagLineDegree
import Definitions.hex_82.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PNumericalSegre
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_fe.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundleLineBase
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagBundleLineBaseProof

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_contractPrime_projIdeal_a6f0a277c50d {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] {N M : ℕ}
    {E : Type} [AddCommGroup E] [Module Ω E] {Φ : Type} [Field Φ] [Algebra Ω Φ] (F : Type)
    [Field F] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (w : Module.Basis (Fin N) Ω E)
    (φ : Fin M → Module.Dual Ω E) (t : Fin N → Φ) :
    FieldNumbers.contractPrime (Function.Embedding.some : K ↪ Option K) (projIdeal F y w φ t) =
      pointIdeal (ι := fun k => bundleIdx ι M ((Function.Embedding.some : K ↪ Option K) k)) F y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagBundleLineBaseProof».«contractPrime_projIdeal» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleLineBaseProof_contractPrime_projIdeal_a6f0a277c50d
