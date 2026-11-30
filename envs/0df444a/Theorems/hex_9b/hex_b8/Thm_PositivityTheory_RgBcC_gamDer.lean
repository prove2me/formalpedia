-- Prove2me | Theorems.hex_9b.hex_b8.Thm_PositivityTheory_RgBcC_gamDer
-- name    : PositivityTheory.RgBcC.gamDer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:55:41.74813+00:00
-- url     : https://prove2.me/theorems/9bb84931-c41c-5bc6-8360-466565357062
-- title:
--   Rg Bc C: gam Der
-- statement:
--   The Rg Bc C construction uses the gam Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/DerTop.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/DerTop.lean#L81-L85

import Definitions.hex_5f.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_SumSingleSmul
import Definitions.hex_5e.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_DerTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgBcC.CxbDer
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem PositivityTheory.RgBcC.gamDer : GamDer := by sorry
