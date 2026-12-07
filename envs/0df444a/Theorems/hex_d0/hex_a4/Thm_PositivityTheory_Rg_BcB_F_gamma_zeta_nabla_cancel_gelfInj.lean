-- Prove2me | Theorems.hex_d0.hex_a4.Thm_PositivityTheory_Rg_BcB_F_gamma_zeta_nabla_cancel_gelfInj
-- name    : PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.gelfInj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:03:46.578791+00:00
-- url     : https://prove2.me/theorems/d0a46462-9fb5-536c-a691-5d9ffe6fc1aa
-- title:
--   gamma zeta nabla cancel: gelf Inj
-- statement:
--   The gamma zeta nabla cancel construction uses the gelf Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean#L218-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean#L218-L237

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
open GelfH GelfM

theorem PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.gelfInj : GelfInj := by sorry
