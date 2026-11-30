-- Prove2me | Theorems.hex_6b.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_DimX_ringKrullDim_localization_int_a550e8f93e51
-- name    : P2M_GroundTheory_Heights__Heights_DimX_ringKrullDim_localization_int_a550e8f93e51
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:51:43.185925+00:00
-- url     : https://prove2.me/theorems/6b5f482d-5392-479b-85ef-1000f57f83fe
-- title:
--   P2 M Ground Theory Heights  Heights Dim X ring Krull Dim localization int a550e8f93e51: P2 M Ground Theory Heights  Heights Dim X ring Krull Dim localization int a550e8f93e51
-- statement:
--   The P2 M Ground Theory Heights  Heights Dim X ring Krull Dim localization int a550e8f93e51 construction uses the P2 M Ground Theory Heights  Heights Dim X ring Krull Dim localization int a550e8f93e51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RingKrullDimLocalizationInt.lean#L14-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RingKrullDimLocalizationInt.lean#L14-L50

import Mathlib
import Definitions.hex_89.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsDimX
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_b2.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RingKrullDimLocalizationInt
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Algebra MvPolynomial TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar)

theorem P2M_GroundTheory_Heights__Heights_DimX_ringKrullDim_localization_int_a550e8f93e51 (B : Type) [CommRing B] [IsDomain B]
    [inst : Algebra ℤ B] [Algebra.FiniteType ℤ B] (hinj : Function.Injective (algebraMap ℤ B)) (t : ℕ)
    (ht : trdeg ℤ B = t) :
    ringKrullDim (Localization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ))) = t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DimX».«ringKrullDim_localization_int» := P2M_GroundTheory_Heights__Heights_DimX_ringKrullDim_localization_int_a550e8f93e51
