-- Prove2me | Theorems.hex_53.hex_94.Thm_GlobalTheory_ScalarPoin_qS_base
-- name    : GlobalTheory.ScalarPoin.qS_base
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:16:45.347656+00:00
-- url     : https://prove2.me/theorems/53948587-a8dc-5496-8b04-83b62c68f590
-- title:
--   Scalar Poin: q S base
-- statement:
--   The Scalar Poin construction uses the q S base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCuspNe.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCuspNe.lean#L23-L31

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_b6.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivCoreUpPf
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralPotentialWeightChartLtTopStatement
import Definitions.hex_4c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarPoincareDetRatioPowerDifferentiableOnStatement
import Definitions.hex_71.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarPoincareDetRatioPowerRmulBorelStatement
import Definitions.hex_6d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricScalarPoincareWeightEqTwoMulPotentialStatement
import Definitions.hex_c3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormScalarPoincareDetRatioLactLeOneStatement
import Definitions.hex_de.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfOrthonormalConjBlockUpperTriangularStatement
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeTsumPowNeZeroOfSingleUnitStatement
import Definitions.hex_00.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.ScalarPoin
open ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst MeasureTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ScalarPoin.qS_base (X : Data E r) {x0 : Frame X.Ψ r} (ho : IsOrth X x0) (k : ℕ) : qS X x0 k x0 = 1 := by sorry
