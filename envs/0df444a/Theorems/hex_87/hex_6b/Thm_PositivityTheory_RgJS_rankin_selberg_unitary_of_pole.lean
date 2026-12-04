-- Prove2me | Theorems.hex_87.hex_6b.Thm_PositivityTheory_RgJS_rankin_selberg_unitary_of_pole
-- name    : PositivityTheory.RgJS.rankin_selberg_unitary_of_pole
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:20:30.34155+00:00
-- url     : https://prove2.me/theorems/876bfde5-c82e-5b19-9f1c-dd562690ba1b
-- title:
--   Rg JS: rankin selberg unitary of pole
-- statement:
--   The Rg JS construction uses the rankin selberg unitary of pole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/ConjugateAnalyticity/RankinSelbergUnitaryOfPole.lean#L162-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/ConjugateAnalyticity/RankinSelbergUnitaryOfPole.lean#L162-L235

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_a2.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_ConjugateAnalyticity_RankinSelbergUnitaryOfPole
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open RankinSelbergUnitary Classical

theorem PositivityTheory.RgJS.rankin_selberg_unitary_of_pole : NormEx → SatTw → RSPole → RSU := by sorry
