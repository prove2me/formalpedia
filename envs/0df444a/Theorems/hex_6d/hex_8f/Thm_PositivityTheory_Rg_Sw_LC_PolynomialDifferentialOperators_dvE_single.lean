-- Prove2me | Theorems.hex_6d.hex_8f.Thm_PositivityTheory_Rg_Sw_LC_PolynomialDifferentialOperators_dvE_single
-- name    : PositivityTheory.Rg.Sw.LC.PolynomialDifferentialOperators.dvE_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:48:57.544809+00:00
-- url     : https://prove2.me/theorems/6d8fe371-f7cc-4b12-9ee3-654bd7e230d8
-- title:
--   Polynomial Differential Operators: dv E single
-- statement:
--   The Polynomial Differential Operators construction uses the dv E single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/PolynomialDerivatives/ComapDomainInlAdd.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/PolynomialDerivatives/ComapDomainInlAdd.lean#L60-L68

import Definitions.hex_2c.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_PairSym
import Definitions.hex_9e.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_ComapDomainInlAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.PolynomialDifferentialOperators
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.LC.PolynomialDifferentialOperators.dvE_single (k : Ix m n) : dvE (Pi.single k 1) = Dk k := by sorry
