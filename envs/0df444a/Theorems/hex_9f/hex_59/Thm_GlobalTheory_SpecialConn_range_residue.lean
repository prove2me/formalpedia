-- Prove2me | Theorems.hex_9f.hex_59.Thm_GlobalTheory_SpecialConn_range_residue
-- name    : GlobalTheory.SpecialConn.range_residue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:47:15.863929+00:00
-- url     : https://prove2.me/theorems/9f597e39-54ff-5c5f-ae34-a6ec5000d2c2
-- title:
--   Special Conn: range residue
-- statement:
--   The Special Conn construction uses the range residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialFibreConnected.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialFibreConnected.lean#L43-L48

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_be.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickFibIsPullback
import Definitions.hex_00.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentOfClopenStatement
import Definitions.hex_1a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentEqOfBasicOpenEqStatement
import Definitions.hex_7e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperFlatAdicSectionsLiftStatement
import Definitions.hex_27.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperFlatSectionEqZeroOfThickeningsStatement
import Definitions.hex_1f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreConnected
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_9b.hex_1f.Thm_GlobalTheory_InvExt_range_residue
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits
noncomputable section
open GlobalTheory GlobalTheory.SpecialConn

theorem GlobalTheory.SpecialConn.range_residue (O : Type) [CommRing O] [IsLocalRing O] :
    Set.range (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) = {IsLocalRing.closedPoint O} := by sorry
