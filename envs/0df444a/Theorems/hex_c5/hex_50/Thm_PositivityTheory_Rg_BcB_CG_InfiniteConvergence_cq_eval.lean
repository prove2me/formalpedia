-- Prove2me | Theorems.hex_c5.hex_50.Thm_PositivityTheory_Rg_BcB_CG_InfiniteConvergence_cq_eval
-- name    : PositivityTheory.Rg.BcB.CG.InfiniteConvergence.cq_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:50:35.961812+00:00
-- url     : https://prove2.me/theorems/c550dd5f-ecf1-5819-afc5-16e6de1ef182
-- title:
--   Infinite Convergence: cq eval
-- statement:
--   The Infinite Convergence construction uses the cq eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PInfConv.lean#L205-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PInfConv.lean#L205-L207

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_23.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset Filter Topology
open PositivityTheory.RgBcC.Bridge
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.InfiniteConvergence

theorem PositivityTheory.Rg.BcB.CG.InfiniteConvergence.cq_eval (m : ℕ) (χ : Fin (m + 1) → ℂ) (s : Fin (m + 1)) : (cq m χ).eval ((m : ℂ) / 2 - χ s) = 0 := by sorry
