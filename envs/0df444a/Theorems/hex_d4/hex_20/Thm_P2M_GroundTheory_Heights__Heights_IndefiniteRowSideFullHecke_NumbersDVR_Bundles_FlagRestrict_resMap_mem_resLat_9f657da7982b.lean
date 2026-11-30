-- Prove2me | Theorems.hex_d4.hex_20.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_mem_resLat_9f657da7982b
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_mem_resLat_9f657da7982b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:49:55.186036+00:00
-- url     : https://prove2.me/theorems/d4204929-8064-5f3b-a787-b51b27107d3a
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Flag Restrict res Map mem res Lat 9f657da7982b: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Heck
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Flag Restrict res Map mem res Lat 9f657da7982b construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Numbers DVR Bundles Flag Restrict res Map mem res Lat 9f657da7982b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFullFlagRestrictFibre.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFullFlagRestrictFibre.lean#L61-L63

import Mathlib
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Definitions.hex_d1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo TensorProduct
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V] {B : ChartBundle O (mseg x) N V}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_mem_resLat_9f657da7982b {s : ∀ k, ι k} {y : stalk O x Q B} (hy : (y : V) ∈ B.lat s) :
    resMap O x Q B y ∈ resLat O x Q B s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«NumbersDVR».«Bundles».«FlagRestrict».«resMap_mem_resLat» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_mem_resLat_9f657da7982b
