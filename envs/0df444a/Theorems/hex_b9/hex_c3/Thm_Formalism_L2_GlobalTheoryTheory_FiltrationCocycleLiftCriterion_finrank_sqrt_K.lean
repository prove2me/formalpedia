-- Prove2me | Theorems.hex_b9.hex_c3.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_finrank_sqrt_K
-- name    : Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.finrank_sqrt_K
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:02:25.749953+00:00
-- url     : https://prove2.me/theorems/b9c36403-c863-5858-909f-4499d271a5c7
-- title:
--   Filtration Cocycle Lift Criterion: finrank sqrt K
-- statement:
--   The Filtration Cocycle Lift Criterion construction uses the finrank sqrt K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL2/TotallyComplexOfNoReal.lean#L197-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL2/TotallyComplexOfNoReal.lean#L197-L205

import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_bc.hex_b5.Def_Formalism_UnipotentAdelicQuotients_ClassNumberQuad
import Definitions.hex_37.hex_c4.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_TotallyComplexOfNoReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes NumberField

theorem Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.finrank_sqrt_K (D : D7) :
    Module.finrank ℚ D.host.K = 2 ∧ ∃ s : D.host.K, s ^ 2 = -(D.host.d : D.host.K) := by sorry
