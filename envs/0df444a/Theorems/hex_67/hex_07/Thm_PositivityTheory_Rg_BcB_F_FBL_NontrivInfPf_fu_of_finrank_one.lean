-- Prove2me | Theorems.hex_67.hex_07.Thm_PositivityTheory_Rg_BcB_F_FBL_NontrivInfPf_fu_of_finrank_one
-- name    : PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf.fu_of_finrank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:55:42.142108+00:00
-- url     : https://prove2.me/theorems/6707184d-9fe9-5743-9aeb-81593a36db48
-- title:
--   Nontriv Inf Pf: fu of finrank one
-- statement:
--   The Nontriv Inf Pf construction uses the fu of finrank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HermitianConvolution/NontrivInfPf.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HermitianConvolution/NontrivInfPf.lean#L37-L39

import Definitions.hex_74.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_NontrivInf
import Definitions.hex_2f.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HermitianConvolution_NontrivInfPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
attribute [local instance] FractionRing.liftAlgebra
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FBL PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf

theorem PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf.fu_of_finrank_one (F : Type) [Field F] [NumberField F] (h : Module.finrank ℚ F = 1) :
    Algebra.FormallyUnramified ℤ (𝓞 F) := by sorry
