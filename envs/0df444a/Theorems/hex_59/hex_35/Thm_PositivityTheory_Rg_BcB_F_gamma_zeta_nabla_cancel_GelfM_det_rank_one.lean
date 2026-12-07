-- Prove2me | Theorems.hex_59.hex_35.Thm_PositivityTheory_Rg_BcB_F_gamma_zeta_nabla_cancel_GelfM_det_rank_one
-- name    : PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM.det_rank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:03:30.540812+00:00
-- url     : https://prove2.me/theorems/5935c19f-69b1-529f-94e1-6129e8b15897
-- title:
--   Gelf M: det rank one
-- statement:
--   The Gelf M construction uses the det rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean#L148-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean#L148-L164

import Definitions.hex_86.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GammaZetaNablaCancel
import Definitions.hex_05.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_DetGelfandMatrixEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel
open PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM
open PowerSeries
variable {n : ℕ}

theorem PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM.det_rank_one (A : Matrix (Fin n) (Fin n) ℂ) :
    (M A + Matrix.replicateCol (Fin 1) (fun _ => -(PowerSeries.X : ℂ⟦X⟧)) * Matrix.replicateRow (Fin 1) (fun _ => (1 : ℂ⟦X⟧))).det =
      (M A).det * (1 - PowerSeries.X * mk (tot A)) := by sorry
