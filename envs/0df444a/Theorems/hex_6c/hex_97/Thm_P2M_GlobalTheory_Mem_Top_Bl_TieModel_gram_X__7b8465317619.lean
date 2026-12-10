-- Prove2me | Theorems.hex_6c.hex_97.Thm_P2M_GlobalTheory_Mem_Top_Bl_TieModel_gram_X__7b8465317619
-- name    : P2M_GlobalTheory_Mem_Top_Bl_TieModel_gram_X__7b8465317619
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:53:52.252664+00:00
-- url     : https://prove2.me/theorems/6c97ecc4-0738-5ffd-81ef-933ea8584bba
-- title:
--   P2 M Global Theory Mem Top Bl Tie Model gram X  7b8465317619: P2 M Global Theory Mem Top Bl Tie Model gram X  7b8465317619
-- statement:
--   The P2 M Global Theory Mem Top Bl Tie Model gram X  7b8465317619 construction uses the P2 M Global Theory Mem Top Bl Tie Model gram X  7b8465317619 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsUniqueIsCrd.lean#L234-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsUniqueIsCrd.lean#L234-L238

import Mathlib
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUniqueIsCrd
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_Mass_UnimodLoc_gram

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
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links

theorem P2M_GlobalTheory_Mem_Top_Bl_TieModel_gram_X__7b8465317619 {B : Base} {f : Fr B.toPre} {T : TwDat B} (w : ColW B f T) : B.sp.X'.gram = 1 := by sorry

alias «GlobalTheory».«Mem».«Top».«Bl».«TieModel».«gram_X'» := P2M_GlobalTheory_Mem_Top_Bl_TieModel_gram_X__7b8465317619
