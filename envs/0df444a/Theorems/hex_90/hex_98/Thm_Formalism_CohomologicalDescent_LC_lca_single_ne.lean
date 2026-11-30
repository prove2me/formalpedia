-- Prove2me | Theorems.hex_90.hex_98.Thm_Formalism_CohomologicalDescent_LC_lca_single_ne
-- name    : Formalism.CohomologicalDescent.LC.lca_single_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:58:03.08568+00:00
-- url     : https://prove2.me/theorems/9098ebc6-6120-4259-9ab4-4d11dca4d85e
-- title:
--   LC: lca single ne
-- statement:
--   The LC construction uses the lca single ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/PathEqOfContentSequence.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/PathEqOfContentSequence.lean#L39-L41

import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_4d.hex_c5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PathEqOfContentSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample

theorem Formalism.CohomologicalDescent.LC.lca_single_ne {q : ℕ} {r a : Fin q} (h : a ≠ r) (A : Fin q → ℕ) :
    (A + Pi.single r 1 : Fin q → ℕ) a = A a := by sorry
