-- Prove2me | Theorems.hex_7c.hex_93.Thm_GlobalTheory_RunLat_latAt_and_spanAt_of_hypC
-- name    : GlobalTheory.RunLat.latAt_and_spanAt_of_hypC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:42:08.528217+00:00
-- url     : https://prove2.me/theorems/7c938264-8693-5a19-a4ef-4bb59b3f79a1
-- title:
--   Run Lat: lat At and span At of hyp C
-- statement:
--   The Run Lat construction uses the lat At and span At of hyp C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LatAtAndSpanAtOfHypC.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LatAtAndSpanAtOfHypC.lean#L35-L47

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_cf.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanInst
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_bf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpA
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_f8.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GamAtOfLawsCore
import Definitions.hex_c8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeightModuleIsLatticeOfShortSeriesSpan
import Definitions.hex_e5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatAtAndSpanAtOfHypC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps GlobalTheory
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.RunLat

theorem GlobalTheory.RunLat.latAt_and_spanAt_of_hypC : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CR Bx CT : ℝ) (S : Scal (recB h.toLawsCore)) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ) (nus : IsDedekindDomain.HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO) → ℝ), EtaleWeightGaps.HypC large₂ (recPlus h j hj) H C2 A2 CR Bx CT S ka wL wF Tn nP nW h0 nus → EtaleWeightGaps.LatAt (recB h.toLawsCore) j ka ∧ ∀ u ∈ ({wF, (recPlus h j hj).wF0 wL wF, ka} : Set (WeightFamilies.Wt D j)), PullbackSections.SpanAt (recPlus h j hj) u := by sorry
