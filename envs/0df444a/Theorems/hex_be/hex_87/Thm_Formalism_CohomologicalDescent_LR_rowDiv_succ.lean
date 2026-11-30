-- Prove2me | Theorems.hex_be.hex_87.Thm_Formalism_CohomologicalDescent_LR_rowDiv_succ
-- name    : Formalism.CohomologicalDescent.LR.rowDiv_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:02:59.775155+00:00
-- url     : https://prove2.me/theorems/be87376b-b913-4f22-bd31-b1dc25d34172
-- title:
--   LR: row Div succ
-- statement:
--   The LR construction uses the row Div succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/RowGenDerivative.lean#L110-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/RowGenDerivative.lean#L110-L130

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_dd.hex_b5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RowGenDerivative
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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility

theorem Formalism.CohomologicalDescent.LR.rowDiv_succ {r n : ℕ} (a b : Fin r) (k : ℕ) (f : MvPolynomial (Fin r × Fin n) ℚ) :
    ((k + 1 : ℕ) : ℚ) • rowDiv ℚ a b (k + 1) f =
      rowDiv ℚ a b k (der r n a b f) - (if a = b then (k : ℚ) • rowDiv ℚ a b k f else 0) := by sorry
