-- Prove2me | Theorems.hex_78.hex_be.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ChernClassOnFlagPair_isFlagPair_self_3da9e3232510
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_ChernClassOnFlagPair_isFlagPair_self_3da9e3232510
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:06:24.613132+00:00
-- url     : https://prove2.me/theorems/78beba9b-3a51-500b-accf-5657592fb41c
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Chern Class On Flag Pair is Flag Pair self 3da9e3232510: P2 M Ground Theory Heights  Heights Numbers DVR Chern Class On Flag Pair is Flag Pair self 3da9
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Chern Class On Flag Pair is Flag Pair self 3da9e3232510 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Chern Class On Flag Pair is Flag Pair self 3da9e3232510 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinCkOnFlagPair.lean#L56-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinCkOnFlagPair.lean#L56-L68

import Mathlib
import Definitions.hex_56.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Inhabit
import Definitions.hex_e7.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerTer
import Definitions.hex_a7.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerFurther
import Definitions.hex_3a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitBis
import Definitions.hex_df.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitAlt
import Definitions.hex_60.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitMore
import Definitions.hex_44.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitFurther
import Definitions.hex_91.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisTer
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_0c.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinCkOnFlagPair
import Theorems.hex_7a.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isFlagPair_self_349f1f6d80b2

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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle)
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IFamily IsFieldIntersection)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (ptIdx ptCoord)
open GroundTheory.Heights₂.Heights.NumbersDVR.ChernClassOnFlagPair

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_ChernClassOnFlagPair_isFlagPair_self_3da9e3232510 {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
    {Ω : Type} [Field Ω] [Algebra O Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
    {y : (Σ k, ι k) → Ω} [(pointIdeal O y).IsPrime] {N : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
    {B : ChartBundle O (segreVec y) N E} {w : Module.Basis (Fin N) Ω E} {x : Fin N → K → ℤ}
    (h : IsFlagFrame y B w x) :
    IsFlagPair ϖ y B B w w x x (fun _ => 1) (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«ChernClassOnFlagPair».«isFlagPair_self» := P2M_GroundTheory_Heights__Heights_NumbersDVR_ChernClassOnFlagPair_isFlagPair_self_3da9e3232510
