-- Prove2me | Theorems.hex_49.hex_2c.Thm_GlobalTheory_Mem_Top_Bl_TieModel_rDim_eq
-- name    : GlobalTheory.Mem.Top.Bl.TieModel.rDim_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:49:44.493328+00:00
-- url     : https://prove2.me/theorems/492c0972-c4ed-5949-8653-08a8969293ca
-- title:
--   Tie Model: r Dim eq
-- statement:
--   The Tie Model construction uses the r Dim eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsUniqueIsCrd.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsUniqueIsCrd.lean#L86-L93

import Mathlib
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUniqueIsCrd
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.TieModel
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Col2 NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable (X : Stages) {px : PreX X.B.toPre} (I : ColIn X.B px) (hX : X.B.fields.Ok)

theorem GlobalTheory.Mem.Top.Bl.TieModel.rDim_eq (U : Set I.ι) (Xg tr) (s : R3.TupU I U) (P ψ) :
    rDim X.toD7 (R3.famR X I hX Set.univ Xg tr).A P ψ (tAll I (R3.ixOf I U s)) = rDim X.toD7 (R3.famR X I hX U Xg tr).A P ψ s := by sorry
