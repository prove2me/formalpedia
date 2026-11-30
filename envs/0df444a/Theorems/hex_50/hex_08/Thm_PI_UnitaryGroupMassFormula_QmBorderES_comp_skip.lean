-- Prove2me | Theorems.hex_50.hex_08.Thm_PI_UnitaryGroupMassFormula_QmBorderES_comp_skip
-- name    : PI.UnitaryGroupMassFormula.QmBorderES.comp_skip
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:45:47.067438+00:00
-- url     : https://prove2.me/theorems/500845c8-7177-4826-868f-af95a0d775dd
-- title:
--   Qm Border ES: comp skip
-- statement:
--   The Qm Border ES construction uses the comp skip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BorderSignIdentity/SkipOneEqSuccAbove.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BorderSignIdentity/SkipOneEqSuccAbove.lean#L81-L84

import Definitions.hex_13.hex_7c.Def_Formalism_PeriodIntegrals_QmBorderES
import Definitions.hex_c0.hex_24.Def_Formalism_PeriodIntegrals_QmColExp
import Definitions.hex_2b.hex_58.Def_Formalism_PeriodIntegrals_QmRowExp
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_39.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BorderSignIdentity_SkipOneEqSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmBorderES

theorem PI.UnitaryGroupMassFormula.QmBorderES.comp_skip {n t : ℕ} (v : Fin (t + 1) → Fin n) (w : Fin (t + 1)) :
    (v ∘ PI.skip1 w : Fin t → Fin n) = v ∘ w.succAbove := by sorry
