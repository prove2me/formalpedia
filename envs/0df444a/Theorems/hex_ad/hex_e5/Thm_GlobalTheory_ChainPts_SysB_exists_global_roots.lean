-- Prove2me | Theorems.hex_ad.hex_e5.Thm_GlobalTheory_ChainPts_SysB_exists_global_roots
-- name    : GlobalTheory.ChainPts.SysB.exists_global_roots
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:07:30.899902+00:00
-- url     : https://prove2.me/theorems/ade527d0-e512-564d-8c61-f548d7671e87
-- title:
--   Sys B: exists global roots
-- statement:
--   The Sys B construction uses the exists global roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalRoots.lean#L76-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalRoots.lean#L76-L122

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_f7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.CechPic
open GlobalTheory.GroupBplus (AffOp Kbar)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB

theorem GlobalTheory.ChainPts.SysB.exists_global_roots : RootSt := by sorry
