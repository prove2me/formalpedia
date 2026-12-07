-- Prove2me | Theorems.hex_71.hex_83.Thm_PositivityTheory_Rg_BcB_F_gamma_zeta_nabla_cancel_GelfH_eq_of_shift
-- name    : PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfH.eq_of_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:03:08.349184+00:00
-- url     : https://prove2.me/theorems/71838f51-7429-5ffb-b62d-d23291973410
-- title:
--   Gelf H: eq of shift
-- statement:
--   The Gelf H construction uses the eq of shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean#L74-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean#L74-L103

import Definitions.hex_86.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GammaZetaNablaCancel
import Definitions.hex_05.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_DetGelfandMatrixEq
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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

theorem PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfH.eq_of_shift : ∀ (N : ℕ) (a b : Multiset ℂ), Multiset.card a + Multiset.card b = N →
    a + sh b = b + sh a → a = b := by sorry
