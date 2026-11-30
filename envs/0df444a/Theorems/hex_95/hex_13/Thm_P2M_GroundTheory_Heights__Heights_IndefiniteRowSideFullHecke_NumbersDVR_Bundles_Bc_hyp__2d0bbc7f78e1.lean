-- Prove2me | Theorems.hex_95.hex_13.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_Bc_hyp__2d0bbc7f78e1
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_Bc_hyp__2d0bbc7f78e1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:57.758693+00:00
-- url     : https://prove2.me/theorems/951308f5-5558-59bb-8321-ed689bf81976
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Bc hyp  2d0bbc7f78e1: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Bc h
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Bc hyp  2d0bbc7f78e1 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Bc hyp  2d0bbc7f78e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SameGenericSymm.lean#L257-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SameGenericSymm.lean#L257-L271

import Mathlib
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_31.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ScaledRankOneLeStandardRankOne
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_Bc_hyp__2d0bbc7f78e1 :
    IsModelOver O (mcIdeal O (bcCoord (Ω₁ := FractionRing O) (ptCoord (Ω := FractionRing O))
        (noCoord (Ω := FractionRing O)))) 0 ∧
      IsBaseChange (FractionRing O) (LinearEquiv.refl (FractionRing O) (Fin 2 → FractionRing O)).toLinearMap ∧
      IsPullBC O (Ω₁ := FractionRing O) (ptCoord (Ω := FractionRing O)) (noCoord (Ω := FractionRing O))
        (LinearEquiv.refl (FractionRing O) (Fin 2 → FractionRing O)).toLinearMap (stdE O (ptCoord (Ω := FractionRing O)))
        (frameBundle O (mseg (bcCoord (Ω₁ := FractionRing O) (ptCoord (Ω := FractionRing O)) (noCoord (Ω := FractionRing O)))) (Pi.basisFun (FractionRing O) (Fin 2))) ∧
      IsPullBC O (Ω₁ := FractionRing O) (ptCoord (Ω := FractionRing O)) (noCoord (Ω := FractionRing O))
        (LinearEquiv.refl (FractionRing O) (Fin 2 → FractionRing O)).toLinearMap
        (cE O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O))
        (frameBundle O (mseg (bcCoord (Ω₁ := FractionRing O) (ptCoord (Ω := FractionRing O)) (noCoord (Ω := FractionRing O)))) (bPi _ (unif_frac_ne O))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«NumbersDVR».«Bundles».«Bc».«hyp₃» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_Bc_hyp__2d0bbc7f78e1
