-- Prove2me | Theorems.hex_a3.hex_ab.Thm_Formalism_CohomologicalDescent_LR_fock_der
-- name    : Formalism.CohomologicalDescent.LR.fock_der
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:37:09.600147+00:00
-- url     : https://prove2.me/theorems/a3ab85ac-7a1c-5b08-ab82-5c90b6148941
-- title:
--   LR: fock der
-- statement:
--   The LR construction uses the fock der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/RowGenDerivative.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/RowGenDerivative.lean#L188-L191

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

theorem Formalism.CohomologicalDescent.LR.fock_der {r n : ℕ} (a b : Fin r) (f g : MvPolynomial (Fin r × Fin n) ℚ) :
    fockQ (der r n a b f) g = fockQ f (der r n b a g) := by sorry
