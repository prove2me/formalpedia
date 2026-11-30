-- Prove2me | Theorems.hex_c5.hex_fb.Thm_P2M_PositivityTheory_RgBcC_LfSt_ChainOf2_fderiv_apply_const__91fe58965e51
-- name    : P2M_PositivityTheory_RgBcC_LfSt_ChainOf2_fderiv_apply_const__91fe58965e51
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:29.140141+00:00
-- url     : https://prove2.me/theorems/c5fb1943-acda-54c8-9e95-f35b0ca1f80e
-- title:
--   P2 M Positivity Theory Rg Bc C Lf St Chain Of2 fderiv apply const  91fe58965e51: P2 M Positivity Theory Rg Bc C Lf St Chain Of2 fderiv apply const  91fe58965e51
-- statement:
--   The P2 M Positivity Theory Rg Bc C Lf St Chain Of2 fderiv apply const  91fe58965e51 construction uses the P2 M Positivity Theory Rg Bc C Lf St Chain Of2 fderiv apply const  91fe58965e51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/FderivApplyConst.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/FderivApplyConst.lean#L34-L38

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

theorem P2M_PositivityTheory_RgBcC_LfSt_ChainOf2_fderiv_apply_const__91fe58965e51 {F : ℝ × Mat n → (ℝ × Mat n →L[ℝ] W)} {q : ℝ × Mat n} (hF : DifferentiableAt ℝ F q)
    (w d : ℝ × Mat n) : fderiv ℝ (fun q' => F q' w) q d = fderiv ℝ F q d w := by sorry

alias «PositivityTheory».«RgBcC».«LfSt».«ChainOf2».«fderiv_apply_const'» := P2M_PositivityTheory_RgBcC_LfSt_ChainOf2_fderiv_apply_const__91fe58965e51
