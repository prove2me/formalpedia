-- Prove2me | Theorems.hex_b0.hex_c4.Thm_PositivityTheory_Rg_BcB_F_gamma_zeta_nabla_cancel_GelfH_filter_eq_of_qm
-- name    : PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfH.filter_eq_of_qm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:03:17.374261+00:00
-- url     : https://prove2.me/theorems/b0c4c7e5-c579-5ec8-a1b3-651c5da37b6d
-- title:
--   Gelf H: filter eq of qm
-- statement:
--   The Gelf H construction uses the filter eq of qm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean#L43-L48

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
open PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfH

theorem PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfH.filter_eq_of_qm {S T : Multiset ℂ} (h : qm S = qm T) : S.filter (· ≠ 0) = T.filter (· ≠ 0) := by sorry
