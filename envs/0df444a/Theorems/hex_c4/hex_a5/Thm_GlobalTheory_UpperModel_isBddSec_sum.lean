-- Prove2me | Theorems.hex_c4.hex_a5.Thm_GlobalTheory_UpperModel_isBddSec_sum
-- name    : GlobalTheory.UpperModel.isBddSec_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:49:19.169992+00:00
-- url     : https://prove2.me/theorems/c4a59e48-23fb-55b8-91ef-2245137b8be1
-- title:
--   Upper Model: is Bdd Sec sum
-- statement:
--   The Upper Model construction uses the is Bdd Sec sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsMulNe.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsMulNe.lean#L30-L47

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_79.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EqZeroOfMulEqZero
import Definitions.hex_ba.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NmatZeroMemBor
import Definitions.hex_97.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIndepForms
import Definitions.hex_03.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormQuotientThetaFlatAttainsSupOffCommonZerosStatement
import Definitions.hex_33.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_QuotientNoPositiveMaxOffCommonZerosStatement
import Definitions.hex_b0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsMulNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open Filter Asymptotics
open GlobalTheory GlobalTheory.UpperModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.UpperModel.isBddSec_sum (X : Data E r) {la : Wt X.Ψ r} {m : ℕ} {f : Fin m → Frame X.Ψ r → ℂ}
    (hf : ∀ q, X.IsBddSec la (f q)) (u : Fin m → ℂ) : X.IsBddSec la fun x => ∑ q, u q * f q x := by sorry
