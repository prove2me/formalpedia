-- Prove2me | Theorems.hex_a6.hex_ea.Thm_PositivityTheory_Rg_Sw_Glob_DCalcH_pderiv_mul_X
-- name    : PositivityTheory.Rg.Sw.Glob.DCalcH.pderiv_mul_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:05.748177+00:00
-- url     : https://prove2.me/theorems/a6ea4e97-cf82-56cd-903e-2e4250643fb5
-- title:
--   DCalc H: pderiv mul X
-- statement:
--   The DCalc H construction uses the pderiv mul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DCalcA.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DCalcA.lean#L44-L49

import Definitions.hex_d9.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DifferenceQuotientIsometryExchangeAlt
import Definitions.hex_05.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DCalcH
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DCalcH.pderiv_mul_X (p : PX m n) (k i : Fin m × Fin n × Bool) :
    pderiv i (p * MvPolynomial.X k) = pderiv i p * MvPolynomial.X k + if i = k then p else 0 := by sorry
