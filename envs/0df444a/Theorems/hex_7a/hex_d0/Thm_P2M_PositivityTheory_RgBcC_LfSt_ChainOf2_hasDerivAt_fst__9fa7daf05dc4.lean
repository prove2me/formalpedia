-- Prove2me | Theorems.hex_7a.hex_d0.Thm_P2M_PositivityTheory_RgBcC_LfSt_ChainOf2_hasDerivAt_fst__9fa7daf05dc4
-- name    : P2M_PositivityTheory_RgBcC_LfSt_ChainOf2_hasDerivAt_fst__9fa7daf05dc4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:11.438409+00:00
-- url     : https://prove2.me/theorems/7ad03315-6c7e-5458-afd9-a586a4d0bfab
-- title:
--   P2 M Positivity Theory Rg Bc C Lf St Chain Of2 has Deriv At fst  9fa7daf05dc4: P2 M Positivity Theory Rg Bc C Lf St Chain Of2 has Deriv At fst  9fa7daf05dc4
-- statement:
--   The P2 M Positivity Theory Rg Bc C Lf St Chain Of2 has Deriv At fst  9fa7daf05dc4 construction uses the P2 M Positivity Theory Rg Bc C Lf St Chain Of2 has Deriv At fst  9fa7daf05dc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/FderivApplyConst.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/FderivApplyConst.lean#L28-L32

import Definitions.hex_63.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_EpowCongr
import Definitions.hex_99.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FderivApplyConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Set Filter
open scoped ContDiff Topology
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.ChainOf2
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt.ChainPf
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem P2M_PositivityTheory_RgBcC_LfSt_ChainOf2_hasDerivAt_fst__9fa7daf05dc4 {U : ℝ × Mat n → W} {s : ℝ} {x : Mat n} (hU : DifferentiableAt ℝ U (s, x)) :
    HasDerivAt (fun t => U (t, x)) (fderiv ℝ U (s, x) (1, 0)) s := by sorry

alias «PositivityTheory».«RgBcC».«LfSt».«ChainOf2».«hasDerivAt_fst'» := P2M_PositivityTheory_RgBcC_LfSt_ChainOf2_hasDerivAt_fst__9fa7daf05dc4
