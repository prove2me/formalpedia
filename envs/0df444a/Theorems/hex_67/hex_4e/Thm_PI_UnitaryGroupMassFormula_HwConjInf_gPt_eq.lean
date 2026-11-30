-- Prove2me | Theorems.hex_67.hex_4e.Thm_PI_UnitaryGroupMassFormula_HwConjInf_gPt_eq
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.gPt_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:58:20.387479+00:00
-- url     : https://prove2.me/theorems/674ef610-6af9-5b65-8ae9-cedf232c8ef6
-- title:
--   Hw Conj Inf: g Pt eq
-- statement:
--   The Hw Conj Inf construction uses the g Pt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/GeneralLinearReduction.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/GeneralLinearReduction.lean#L13-L16

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Definitions.hex_9d.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GeneralLinearReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf

theorem PI.UnitaryGroupMassFormula.HwConjInf.gPt_eq {n : ℕ} (g : GL (Fin n) ℂ) : gPt g = mPt g.val := by sorry
