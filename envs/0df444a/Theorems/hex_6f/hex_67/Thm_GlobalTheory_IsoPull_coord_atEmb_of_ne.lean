-- Prove2me | Theorems.hex_6f.hex_67.Thm_GlobalTheory_IsoPull_coord_atEmb_of_ne
-- name    : GlobalTheory.IsoPull.coord_atEmb_of_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:35.767911+00:00
-- url     : https://prove2.me/theorems/6f672a38-a0a2-55f5-9289-21e9d462a088
-- title:
--   Iso Pull: coord at Emb of ne
-- statement:
--   The Iso Pull construction uses the coord at Emb of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RingEquivPlaceCorrespondencePlaceUnder.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RingEquivPlaceCorrespondencePlaceUnder.lean#L38-L43

import Mathlib
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_TendstoUnderCofinite
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix
open GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.IsoPull
variable {E : Type} [Field E]

theorem GlobalTheory.IsoPull.coord_atEmb_of_ne {σ τ : E →+* ℂ} (h : InfinitePlace.mk σ ≠ InfinitePlace.mk τ) (z : ℂ) :
    coord σ (atEmb τ z) = 0 := by sorry
