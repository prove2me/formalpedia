-- Prove2me | Theorems.hex_9f.hex_b8.Thm_GlobalTheory_FlatModel_flat_injective_dvr
-- name    : GlobalTheory.FlatModel.flat_injective_dvr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:00:18.937649+00:00
-- url     : https://prove2.me/theorems/9fb8b441-5ae4-5546-9dbe-5553abeff0f0
-- title:
--   Flat Model: flat injective dvr
-- statement:
--   The Flat Model construction uses the flat injective dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeCompleteConnected.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeCompleteConnected.lean#L7-L18

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_bb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCompleteConnected
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlatModel
open GlobalTheory GlobalTheory.FlatModel

theorem GlobalTheory.FlatModel.flat_injective_dvr {V O : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing O] [IsDomain O]
    (φ : V →+* O) (hφ : Function.Injective φ) : Flat (Spec.map (CommRingCat.ofHom φ)) := by sorry
