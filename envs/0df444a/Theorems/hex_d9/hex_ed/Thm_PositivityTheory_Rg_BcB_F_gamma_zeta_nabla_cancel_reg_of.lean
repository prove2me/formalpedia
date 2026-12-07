-- Prove2me | Theorems.hex_d9.hex_ed.Thm_PositivityTheory_Rg_BcB_F_gamma_zeta_nabla_cancel_reg_of
-- name    : PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.reg_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:05:01.997159+00:00
-- url     : https://prove2.me/theorems/d9ed7b6e-c1b6-58bc-a30c-f3b1abb76513
-- title:
--   gamma zeta nabla cancel: reg of
-- statement:
--   The gamma zeta nabla cancel construction uses the reg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/ConjEqConjugate.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/ConjEqConjugate.lean#L110-L117

import Definitions.hex_86.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GammaZetaNablaCancel
import Definitions.hex_7c.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ConjEqConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel
open PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.SpectralAccumulation
open RegH

theorem PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.reg_of (h : GelfInj) : Reg := by sorry
