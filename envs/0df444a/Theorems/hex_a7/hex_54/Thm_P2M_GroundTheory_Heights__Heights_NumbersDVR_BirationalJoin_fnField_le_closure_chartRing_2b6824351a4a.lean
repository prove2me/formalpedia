-- Prove2me | Theorems.hex_a7.hex_54.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_fnField_le_closure_chartRing_2b6824351a4a
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_fnField_le_closure_chartRing_2b6824351a4a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:52:08.404342+00:00
-- url     : https://prove2.me/theorems/a75446f5-179e-5f4b-9472-19f10cfea97f
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Birational Join fn Field le closure chart Ring 2b6824351a4a: P2 M Ground Theory Heights  Heights Numbers DVR Birational Join fn Field le closure chart R
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Birational Join fn Field le closure chart Ring 2b6824351a4a construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Birational Join fn Field le closure chart Ring 2b6824351a4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinBirationalJoin.lean#L40-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinBirationalJoin.lean#L40-L65

import Mathlib
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitLine
import Definitions.hex_69.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinBirationalJoin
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
open ReciprocityTheory.ChartRestriction.G.Geo (chartRing)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord fnField)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] {ι : K → Type} {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_fnField_le_closure_chartRing_2b6824351a4a (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k)
    (hc : segreVec y c ≠ 0) :
    fnField O y ≤ Subfield.closure (chartRing O (segreVec y) c : Set Ω) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BirationalJoin».«fnField_le_closure_chartRing» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_fnField_le_closure_chartRing_2b6824351a4a
