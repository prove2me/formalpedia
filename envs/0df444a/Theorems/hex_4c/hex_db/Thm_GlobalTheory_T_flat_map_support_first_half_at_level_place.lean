-- Prove2me | Theorems.hex_4c.hex_db.Thm_GlobalTheory_T_flat_map_support_first_half_at_level_place
-- name    : GlobalTheory.T.flat_map_support_first_half_at_level_place
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:56:26.334599+00:00
-- url     : https://prove2.me/theorems/4cdb7e8c-8976-5d3d-ac27-a042d052cc8b
-- title:
--   T: flat map support first half at level place
-- statement:
--   The T construction uses the flat map support first half at level place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlatMapSupportFirstHalfAtLevelPlaceStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlatMapSupportFirstHalfAtLevelPlaceStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapSupportFirstHalfAtLevelPlace
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_26.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapSupportFirstHalfAtLevelPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_map_support_first_half_at_level_place : ∀ (D : D7), OmLoc D → FlatBF D → GlobalTheory.LocFlat.SymCollapse → GSupp1 D := by sorry
