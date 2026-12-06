-- Prove2me | Theorems.hex_95.hex_ba.Thm_PositivityTheory_Rg_BcB_CG_InfiniteConvergence_defect_Cmul
-- name    : PositivityTheory.Rg.BcB.CG.InfiniteConvergence.defect_Cmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:51:23.730282+00:00
-- url     : https://prove2.me/theorems/95ba9464-4b19-52be-83ee-7bece42dfe67
-- title:
--   Infinite Convergence: defect Cmul
-- statement:
--   The Infinite Convergence construction uses the defect Cmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PInfConv.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PInfConv.lean#L60-L62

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

theorem PositivityTheory.Rg.BcB.CG.InfiniteConvergence.defect_Cmul (t : ℕ → ℂ) (m N : ℕ) (c : ℂ) (P : ℂ[X]) :
    defect t m N (Polynomial.C c * P) = Polynomial.C c * defect t m N P := by sorry
