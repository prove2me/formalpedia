-- Prove2me | Theorems.hex_60.hex_ae.Thm_GlobalTheory_Mem_Top_Bl_step_colW_pinned
-- name    : GlobalTheory.Mem.Top.Bl.step_colW_pinned
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:19:41.637693+00:00
-- url     : https://prove2.me/theorems/60aee23b-9512-54a6-ac32-0804c66d909a
-- title:
--   Bl: step col W pinned
-- statement:
--   The Bl construction uses the step col W pinned property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepColWPinned.lean#L28-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepColWPinned.lean#L28-L55

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotConditionOfFalse
import Definitions.hex_7e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetsInOfIsTw
import Definitions.hex_30.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHalfSelectionSplitPlacesBase
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepColWPinned
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain

theorem GlobalTheory.Mem.Top.Bl.step_colW_pinned (h2b : StandardLattice.SiegelMassRatioCM) :
    Step KPx (fun _ _ _ _ => True) fun K B f T => ∃ w : ColW B f T, Pinned K B f T w := by sorry
