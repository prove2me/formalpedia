-- Prove2me | Theorems.hex_66.hex_e6.Thm_PI_NRCW_psiInf_of_trace
-- name    : PI.NRCW.psiInf_of_trace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:44:30.74317+00:00
-- url     : https://prove2.me/theorems/66e6b3ab-9113-58fc-a8d1-ee3ec955ea2d
-- title:
--   NRCW: psi Inf of trace
-- statement:
--   The NRCW construction uses the psi Inf of trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/Development.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/Development.lean#L55-L66

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_7f.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_IsLoUniConjTranspose
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.PairValDefs Matrix IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem PI.NRCW.psiInf_of_trace (g : ℕ) (a b : K) (k : ℤ) (hk : Algebra.trace ℚ K (a + b) = (g : ℚ) * k) :
    psiInf g (-(star a + b)) = 1 := by sorry
