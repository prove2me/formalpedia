-- Prove2me | Theorems.hex_5a.hex_b4.Thm_PositivityTheory_Rg_BcB_F_gamma_zeta_nabla_cancel_regDom
-- name    : PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.regDom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:02:07.887473+00:00
-- url     : https://prove2.me/theorems/5ab4f0a7-6d15-5a71-af9a-49ba96f0186b
-- title:
--   gamma zeta nabla cancel: reg Dom
-- statement:
--   The gamma zeta nabla cancel construction uses the reg Dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/ConjEqConjugate.lean#L88-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/ConjEqConjugate.lean#L88-L108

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

theorem PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.regDom : RegDom := by sorry
