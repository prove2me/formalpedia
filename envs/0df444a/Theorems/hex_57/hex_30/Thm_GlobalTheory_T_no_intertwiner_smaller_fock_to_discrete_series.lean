-- Prove2me | Theorems.hex_57.hex_30.Thm_GlobalTheory_T_no_intertwiner_smaller_fock_to_discrete_series
-- name    : GlobalTheory.T.no_intertwiner_smaller_fock_to_discrete_series
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:44:28.139923+00:00
-- url     : https://prove2.me/theorems/5730bf49-09ed-5f7b-9c0a-e94212aff75d
-- title:
--   T: no intertwiner smaller fock to discrete series
-- statement:
--   The T construction uses the no intertwiner smaller fock to discrete series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NoIntertwinerSmallerFockToDiscreteSeriesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NoIntertwinerSmallerFockToDiscreteSeriesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_02.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoIntertwinerSmallerFockToDiscreteSeries
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoIntertwinerSmallerFockToDiscreteSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.no_intertwiner_smaller_fock_to_discrete_series : ∀ X : ProvA, admH1 X → admH2 X → DiscreteSeriesBlattner X → admQ5 X → ArchimedeanRallisFifth X := by sorry
