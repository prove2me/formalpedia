-- Prove2me | Theorems.hex_88.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPairValueIndependence_polyNum_congr_5bcee5daa990
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPairValueIndependence_polyNum_congr_5bcee5daa990
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:50:02.484045+00:00
-- url     : https://prove2.me/theorems/888fb4f4-4841-5dd5-80a0-f04d19012dda
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Pair Value Independence poly Num congr 5bcee5daa990: P2 M Ground Theory Heights  Heights Numbers DVR Flag Pair Value Independence poly Num congr 5b
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Pair Value Independence poly Num congr 5bcee5daa990 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Pair Value Independence poly Num congr 5bcee5daa990 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagPairValueIndep.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagPairValueIndep.lean#L16-L31

import Mathlib
import Definitions.hex_9a.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisLast
import Definitions.hex_71.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerAlt
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_c2.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagPairValueIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagPairValueIndependence

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPairValueIndependence_polyNum_congr_5bcee5daa990 {F : Type*} [Field F] {K : Type} [Fintype K] {κ : K → Type} [∀ k, Fintype (κ k)]
    (I : ReciprocityTheory.ChartRestriction.G.AI.I1.IFamily F κ) (W : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRingOver F κ)) (n : ℕ)
    {m : ℕ} {deg₁ deg₂ : Fin m → K → ℤ} (P : MvPolynomial (Fin m) ℤ)
    (h : ∀ s ∈ P.vars, deg₁ s = deg₂ s) :
    IndefiniteRowSideFullHecke.NumbersDVR.Bundles.polyNum I W n deg₁ P = IndefiniteRowSideFullHecke.NumbersDVR.Bundles.polyNum I W n deg₂ P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagPairValueIndependence».«polyNum_congr» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagPairValueIndependence_polyNum_congr_5bcee5daa990
