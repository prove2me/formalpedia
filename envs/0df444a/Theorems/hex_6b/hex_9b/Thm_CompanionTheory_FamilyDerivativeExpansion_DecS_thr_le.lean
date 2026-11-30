-- Prove2me | Theorems.hex_6b.hex_9b.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_thr_le
-- name    : CompanionTheory.FamilyDerivativeExpansion.DecS.thr_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T17:14:26.837799+00:00
-- url     : https://prove2.me/theorems/6b9b2638-2684-5628-889b-d0d6b246c81a
-- title:
--   Dec S: thr le
-- statement:
--   The Dec S construction uses the thr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneEstimates/DecSender.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneEstimates/DecSender.lean#L23-L44

import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_bd.hex_86.Def_CompanionTheory_AutomorphicTheory_KFiniteVectors_KDecay
import Definitions.hex_23.hex_46.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_DecSender
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData ReciprocityTheory.ChartRestriction.DS
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.FamilyDerivativeExpansion CompanionTheory.FamilyDerivativeExpansion.DecS

theorem CompanionTheory.FamilyDerivativeExpansion.DecS.thr_le {n : ℕ} (hn : 1 ≤ n) (ε : Fin n → Bool) : thrStar ε ≤ 40 * (n : ℝ) ^ 3 := by sorry
