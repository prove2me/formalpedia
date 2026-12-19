-- Prove2me | Theorems.hex_6f.hex_ce.Thm_GlobalTheory_T_reciprocity_kernel_service
-- name    : GlobalTheory.T.reciprocity_kernel_service
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:39:02.260601+00:00
-- url     : https://prove2.me/theorems/6fcedd09-ca2d-5513-8ee9-cc555410573c
-- title:
--   T: reciprocity kernel service
-- statement:
--   The T construction uses the reciprocity kernel service property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ReciprocityKernelServiceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ReciprocityKernelServiceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReciprocityKernelService
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_cc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReciprocityKernelServiceStatement
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reciprocity_kernel_service : GlobalTheory.Published.GlobalArtinReciprocity → ∀ {hL : GlobalTheory.Published.LocalLanglandsGL} (p : Prm hL), Row (Bd := BdRec) (IsGoodE p.s) (LinkR p) (ServH (Bd := BdRec) fun _ _ _ R => R.T.ker) := by sorry
