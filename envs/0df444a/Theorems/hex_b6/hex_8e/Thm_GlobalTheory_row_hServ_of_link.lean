-- Prove2me | Theorems.hex_b6.hex_8e.Thm_GlobalTheory_row_hServ_of_link
-- name    : GlobalTheory.row_hServ_of_link
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T18:53:32.533078+00:00
-- url     : https://prove2.me/theorems/b68ec65d-66bf-56c7-a38e-b8442cc8246b
-- title:
--   Global Theory: row h Serv of link
-- statement:
--   The Global Theory construction uses the row h Serv of link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeServiceGlobalReciprocity.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeServiceGlobalReciprocity.lean#L11-L17

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Definitions.hex_cc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReciprocityKernelServiceStatement
import Definitions.hex_31.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowHServOfKerServ
import Definitions.hex_9d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeServiceGlobalReciprocity
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
open GlobalTheory

theorem GlobalTheory.row_hServ_of_link : GlobalTheory.Published.GlobalArtinReciprocity → ∀ {hL : GlobalTheory.Published.LocalLanglandsGL} (p : Prm hL) (Lk : LkT Bundle),
    (∀ (K : Ctx) (β : BPt K) (c : ℝ) (b : Bundle β.D β.O c), Lk K β c b → LinkR p K β c b.R) →
    R1.SerreConditionAtBundlePoints (IsGoodE p.s) Lk := by sorry
