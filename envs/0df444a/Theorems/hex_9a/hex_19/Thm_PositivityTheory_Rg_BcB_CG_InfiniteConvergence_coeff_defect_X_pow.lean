-- Prove2me | Theorems.hex_9a.hex_19.Thm_PositivityTheory_Rg_BcB_CG_InfiniteConvergence_coeff_defect_X_pow
-- name    : PositivityTheory.Rg.BcB.CG.InfiniteConvergence.coeff_defect_X_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:51:15.317999+00:00
-- url     : https://prove2.me/theorems/9a19f9f7-75e7-5ca9-a64f-54d78c105d73
-- title:
--   Infinite Convergence: coeff defect X pow
-- statement:
--   The Infinite Convergence construction uses the coeff defect X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PInfConv.lean#L100-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PInfConv.lean#L100-L112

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

theorem PositivityTheory.Rg.BcB.CG.InfiniteConvergence.coeff_defect_X_pow (t : ℕ → ℂ) (m N r : ℕ) :
    (defect t m N (X ^ r)).coeff (r + N) = (r : ℂ) - t 0 := by sorry
