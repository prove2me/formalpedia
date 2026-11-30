-- Prove2me | Theorems.hex_9b.hex_0c.Thm_PositivityTheory_RgBcC_eigProd
-- name    : PositivityTheory.RgBcC.eigProd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:09.691494+00:00
-- url     : https://prove2.me/theorems/9b0c8a23-96c8-5e4e-9a18-e66b7a12dea8
-- title:
--   Rg Bc C: eig Prod
-- statement:
--   The Rg Bc C construction uses the eig Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/EpowMulOfKill.lean#L143-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/EpowMulOfKill.lean#L143-L173

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_64.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_EpowMulOfKill
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC.Cxeeig
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem PositivityTheory.RgBcC.eigProd : EigProd := by sorry
