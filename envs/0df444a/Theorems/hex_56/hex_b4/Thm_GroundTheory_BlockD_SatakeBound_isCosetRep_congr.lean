-- Prove2me | Theorems.hex_56.hex_b4.Thm_GroundTheory_BlockD_SatakeBound_isCosetRep_congr
-- name    : GroundTheory.BlockD.SatakeBound.isCosetRep_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:47:08.962914+00:00
-- url     : https://prove2.me/theorems/56b4ddfa-a406-577b-9293-749f936d9c86
-- title:
--   Satake Bound: is Coset Rep congr
-- statement:
--   The Satake Bound construction uses the is Coset Rep congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean#L18-L25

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

theorem GroundTheory.BlockD.SatakeBound.isCosetRep_congr (h : IsCosetRep (K : Set G) α R) {k₁ k₂ : G} (h₁ : k₁ ∈ K) (h₂ : k₂ ∈ K) :
    IsCosetRep (K : Set G) (k₁ * α * k₂) R := by sorry
