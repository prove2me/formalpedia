-- Prove2me | Theorems.hex_b7.hex_e9.Thm_Formalism_CohomologicalDescent_LA_initial_minor_mem_det_span
-- name    : Formalism.CohomologicalDescent.LA.initial_minor_mem_det_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T22:49:56.78604+00:00
-- url     : https://prove2.me/theorems/b7e98ebb-5c7e-4cd9-bb3f-e9a310001baf
-- title:
--   LA: initial minor mem det span
-- statement:
--   The LA construction uses the initial minor mem det span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/ProdInitialMinorsMemDetSpan.lean#L818-L852
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/ProdInitialMinorsMemDetSpan.lean#L818-L852

import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_44.hex_f3.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PadicValIntProdElevenMultiples
import Definitions.hex_0e.hex_e2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_JointExactExponentStopHigh
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LA
open Formalism.GradedWeylDivisibility

theorem Formalism.CohomologicalDescent.LA.initial_minor_mem_det_span (s : ℕ) (I : Fin s → Fin 2) (hs : s ≤ 2) :
    initMinor ℤ I hs ∈ detPowMulMonomialSpan (if s = 2 then 1 else 0) (if s = 1 then 1 else 0) := by sorry
