-- Prove2me | Theorems.hex_55.hex_f5.Thm_CompanionTheory_PieriExpansion_Fd_harish_chandra_formal_degree
-- name    : CompanionTheory.PieriExpansion.Fd.harish_chandra_formal_degree
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:05:41.984218+00:00
-- url     : https://prove2.me/theorems/55f5ec7c-fdc8-55aa-b9cf-7710d34c2490
-- title:
--   Fd: harish chandra formal degree
-- statement:
--   The Fd construction uses the harish chandra formal degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/HarishChandraFormalDegree.lean#L36-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/HarishChandraFormalDegree.lean#L36-L54

import Definitions.hex_41.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_FormalDegreeConstantDiscrete
import Definitions.hex_a7.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_FinalExists
import Definitions.hex_cc.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiGelfand
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Definitions.hex_5b.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFormalDegree_VUnitInvVal
import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
import Definitions.hex_27.hex_d9.Def_CompanionTheory_AutomorphicTheory_PieriRules_HarishChandraFormalDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open CompanionTheory CompanionTheory.PieriExpansion CompanionTheory.PieriExpansion.Fd
open PI.UpqRep ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem CompanionTheory.PieriExpansion.Fd.harish_chandra_formal_degree : HCFdegG := by sorry
