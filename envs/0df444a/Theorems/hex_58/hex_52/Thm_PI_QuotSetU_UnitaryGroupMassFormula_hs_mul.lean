-- Prove2me | Theorems.hex_58.hex_52.Thm_PI_QuotSetU_UnitaryGroupMassFormula_hs_mul
-- name    : PI.QuotSetU.UnitaryGroupMassFormula.hs_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:19:14.503504+00:00
-- url     : https://prove2.me/theorems/58527ddb-7134-4f7e-b47e-ad6ed0ae5e71
-- title:
--   Unitary Group Mass Formula: hs mul
-- statement:
--   The Unitary Group Mass Formula construction uses the hs mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryQuotientCompactness/MaximalCompactIsCompact.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryQuotientCompactness/MaximalCompactIsCompact.lean#L56-L59

import Definitions.hex_51.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_SsetGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula
open PI PI.QuotSetU

theorem PI.QuotSetU.UnitaryGroupMassFormula.hs_mul (k r : ℕ) (i : Fin (2 * r + k + 1)) : hs k r i * hs k r (hσ k r i) = 1 := by sorry
