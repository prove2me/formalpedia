-- Prove2me | Theorems.hex_62.hex_d6.Thm_PositivityTheory_RgJS_jacquet_shalika_rigidity_of_bound
-- name    : PositivityTheory.RgJS.jacquet_shalika_rigidity_of_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:04:01.525147+00:00
-- url     : https://prove2.me/theorems/62d6665f-66df-5c9f-8001-9aefe21dea33
-- title:
--   Rg JS: jacquet shalika rigidity of bound
-- statement:
--   The Rg JS construction uses the jacquet shalika rigidity of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/RigidityCriterion/JacquetShalikaRigidityOfBound.lean#L37-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/RigidityCriterion/JacquetShalikaRigidityOfBound.lean#L37-L129

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_cf.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_RigidityCriterion_JacquetShalikaRigidityOfBound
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
open RigidityLemmas

theorem PositivityTheory.RgJS.jacquet_shalika_rigidity_of_bound : AbsRig → UnitEx → SatTw → DetOne → PrimeOff → RSU → GlobalTheory.Published.JacquetShalikaBound →
    GlobalTheory.Published.JacquetShalikaRigidity := by sorry
