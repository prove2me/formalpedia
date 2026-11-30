-- Prove2me | Theorems.hex_4e.hex_f7.Thm_GlobalTheory_Proof_StabilizerGroupMap_columnStabilisersTrivial_iff
-- name    : GlobalTheory.Proof.StabilizerGroupMap.columnStabilisersTrivial_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:34:31.815646+00:00
-- url     : https://prove2.me/theorems/4ef7f837-d553-4450-82d2-4044f799e2c8
-- title:
--   Stabilizer Group Map: column Stabilisers Trivial iff
-- statement:
--   The Stabilizer Group Map construction uses the column Stabilisers Trivial iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StabilizerGroupMap.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StabilizerGroupMap.lean#L53-L55

import Mathlib
import Definitions.hex_5f.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ColumnStabiliser
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_84.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabilizerGroupMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.StabilizerGroupMap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice
open scoped TensorProduct

theorem GlobalTheory.Proof.StabilizerGroupMap.columnStabilisersTrivial_iff :
    GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser.ColumnStabilisersTrivial ↔ GlobalTheory.IndefiniteRowSideFullHecke.ColumnStabiliser.ColStabTrivial := by sorry
