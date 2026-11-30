-- Prove2me | Theorems.hex_66.hex_cd.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_room
-- name    : CompanionTheory.FamilyDerivativeExpansion.DecS.room
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T17:14:33.687422+00:00
-- url     : https://prove2.me/theorems/66cd9bcd-bd74-5ca3-9786-097989379114
-- title:
--   Dec S: room
-- statement:
--   The Dec S construction uses the room property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneEstimates/DecSender.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneEstimates/DecSender.lean#L46-L51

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

theorem CompanionTheory.FamilyDerivativeExpansion.DecS.room {n : ℕ} (hn : 1 ≤ n) (ε : Fin n → Bool) {h : ℝ} (hh : 120 * (n : ℝ) ^ 3 ≤ h) :
    thrStar ε + (h / 8 + 1) < h := by sorry
