-- Prove2me | Theorems.hex_4e.hex_76.Thm_PI_WSF_evA_ht_eq
-- name    : PI.WSF.evA_ht_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:58:49.938934+00:00
-- url     : https://prove2.me/theorems/4e768d1f-91d8-44e2-b62c-adf2a73460c9
-- title:
--   WSF: ev A ht eq
-- statement:
--   The WSF construction uses the ev A ht eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SchurOrthogonality/ConstructionA.lean#L46-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SchurOrthogonality/ConstructionA.lean#L46-L62

import Definitions.hex_67.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SchurOrthogonality_InstMeasurableSpaceMat
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b5.hex_15.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwinLemmas
import Definitions.hex_55.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SchurOrthogonality_ConstructionA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WSF
open Formalism.BasicNotions MvPolynomial MeasureTheory

theorem PI.WSF.evA_ht_eq {N : ℕ} (μ : Fin N → ℕ) :
    ∑ a : Fin N, (a.val : ℤ) * (μ a : ℤ) =
      ∑ k : Fin N, ((∑ a : Fin N, (μ a : ℤ)) - ∑ a : Fin N with a.val < k.val + 1, (μ a : ℤ)) := by sorry
