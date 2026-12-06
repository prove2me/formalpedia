-- Prove2me | Theorems.hex_4f.hex_50.Thm_PositivityTheory_RgFd_psiNorm
-- name    : PositivityTheory.RgFd.psiNorm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:41:48.761721+00:00
-- url     : https://prove2.me/theorems/4f504757-d8ad-5291-beb8-d6471c6441b6
-- title:
--   Rg Fd: psi Norm
-- statement:
--   The Rg Fd construction uses the psi Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/ExplicitFunctionSquareIntegrable.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/ExplicitFunctionSquareIntegrable.lean#L9-L9

import Definitions.hex_63.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_NormIndOfSteps
import Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
import Definitions.hex_8a.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CoefPow
import Definitions.hex_06.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_ExplicitFunctionSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgFd
open PositivityTheory.RgDs

theorem PositivityTheory.RgFd.psiNorm : PsiNorm := by sorry
