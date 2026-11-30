-- Prove2me | Theorems.hex_6b.hex_1c.Thm_P2M_GlobalTheory_NilLift_ext_mulVec__da5ee5a4c5e7
-- name    : P2M_GlobalTheory_NilLift_ext_mulVec__da5ee5a4c5e7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:12:19.718811+00:00
-- url     : https://prove2.me/theorems/6b1c1767-0f62-5290-9016-bcb36be3a4e6
-- title:
--   P2 M Global Theory Nil Lift ext mul Vec  da5ee5a4c5e7: P2 M Global Theory Nil Lift ext mul Vec  da5ee5a4c5e7
-- statement:
--   The P2 M Global Theory Nil Lift ext mul Vec  da5ee5a4c5e7 construction uses the P2 M Global Theory Nil Lift ext mul Vec  da5ee5a4c5e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsStabilizerNilradicalLiftOfIsotropic.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsStabilizerNilradicalLiftOfIsotropic.lean#L152-L155

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_2b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStabilizerNilradicalLiftOfIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.NilLift
variable {n : ℕ}

theorem P2M_GlobalTheory_NilLift_ext_mulVec__da5ee5a4c5e7 {X Y : Matrix (Fin n) (Fin n) ℂ} (h : ∀ u, X *ᵥ u = Y *ᵥ u) : X = Y := by sorry

alias «GlobalTheory».«NilLift».«ext_mulVec'» := P2M_GlobalTheory_NilLift_ext_mulVec__da5ee5a4c5e7
