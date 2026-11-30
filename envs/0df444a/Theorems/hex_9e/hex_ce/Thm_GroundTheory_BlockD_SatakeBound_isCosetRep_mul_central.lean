-- Prove2me | Theorems.hex_9e.hex_ce.Thm_GroundTheory_BlockD_SatakeBound_isCosetRep_mul_central
-- name    : GroundTheory.BlockD.SatakeBound.isCosetRep_mul_central
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:47:06.123731+00:00
-- url     : https://prove2.me/theorems/9ece58bd-cb88-54b0-8b9a-1b9649249cb8
-- title:
--   Satake Bound: is Coset Rep mul central
-- statement:
--   The Satake Bound construction uses the is Coset Rep mul central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean#L53-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean#L53-L75

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
import Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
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
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.SatakeBound
open HeckeCharacterZeroLocus.ThmBIn
variable {G : Type} [Group G] {K : Subgroup G} {α : G} {R : Finset G}

theorem GroundTheory.BlockD.SatakeBound.isCosetRep_mul_central (h : IsCosetRep (K : Set G) α R) {z : G} (hz : ∀ g, z * g = g * z) :
    IsCosetRep (K : Set G) (z * α) (R.map (Equiv.mulLeft z).toEmbedding) := by sorry
