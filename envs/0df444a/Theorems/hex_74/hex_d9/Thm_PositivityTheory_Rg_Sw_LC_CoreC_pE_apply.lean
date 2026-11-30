-- Prove2me | Theorems.hex_74.hex_d9.Thm_PositivityTheory_Rg_Sw_LC_CoreC_pE_apply
-- name    : PositivityTheory.Rg.Sw.LC.CoreC.pE_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:25:48.134916+00:00
-- url     : https://prove2.me/theorems/74d9e99a-117c-455d-870d-514695e8ba47
-- title:
--   Core C: p E apply
-- statement:
--   The Core C construction uses the p E apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/PolynomialDerivatives/PartialDerivZeroSecondFamily.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/PolynomialDerivatives/PartialDerivZeroSecondFamily.lean#L21-L21

import Definitions.hex_38.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_CoeffSmulX
import Definitions.hex_c3.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_PartialDerivZeroSecondFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finsupp
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
open PositivityTheory.Rg.Sw.LC.CoreC
open PositivityTheory.Rg.Sw G
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.LC.CoreC.pE_apply (k : Fin m × Fin n × Bool) : pE k = (k.1, k.2.1, !k.2.2) := by sorry

attribute [defeq] PositivityTheory.Rg.Sw.LC.CoreC.pE_apply
