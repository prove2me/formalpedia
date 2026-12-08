-- Prove2me | Theorems.hex_9f.hex_31.Thm_GlobalTheory_ArchDefinite_exists_archInM
-- name    : GlobalTheory.ArchDefinite.exists_archInM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:50:13.210664+00:00
-- url     : https://prove2.me/theorems/9f316f27-e8d3-5dd4-b7d5-c9e650d74c68
-- title:
--   Arch Definite: exists arch In M
-- statement:
--   The Arch Definite construction uses the exists arch In M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ThetaArchimedeanDataDefiniteModelsNonempty.lean#L150-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ThetaArchimedeanDataDefiniteModelsNonempty.lean#L150-L286

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f5.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_InnerEuclideanEmbeddingEqAverage
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_e1.hex_f3.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneCusp
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_e1.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradStatementPfB
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ValAtAlgebraMap
import Definitions.hex_80.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPfB
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfDefinite
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_TranscendenceDegreeRatiosCuspFormsComponents
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_a0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CurvatureMarginsDefiniteCaseStatement
import Definitions.hex_1a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_RunWeightDominantAndGapsDefiniteCaseStatement
import Definitions.hex_2e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCuspFormNonzeroEveryComponentStatement
import Definitions.hex_7d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ThetaArchimedeanDataDefiniteModelsNonempty
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
noncomputable section
open GlobalTheory GlobalTheory.ArchDefinite
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ArchDefinite.exists_archInM (X : Data E r) (hr : 0 < r) (hp : X.p0 = 0) (hΨ : Nonempty X.Ψ) (L F : Wt X.Ψ r) (T N : ℕ)
    (hn : 2 ≤ nd X) (hT : 11 * nd X ^ 2 ≤ T) (hL : IsStrictDom X L)
    (hgap : ∀ (τ : X.Ψ) (a b : Fin r), (b : ℕ) = a + 1 →
      (F - kapW X - nd X • L) τ b + 2 * (L τ a - L τ b) ≤ (F - kapW X - nd X • L) τ a)
    (w : Fin N → Frame X.Ψ r → ℂ) (hw : ∀ k, w k ∈ X.SSgt L 0) (hw0 : ∀ x ∈ X.dom, ∃ k, w k x ≠ 0)
    (th2 : Frame X.Ψ r → ℂ) (h2 : th2 ∈ X.SSgt ((nd X + 4) • L - F) 0) (h20 : ∃ x ∈ X.dom, th2 x ≠ 0)
    (thp : Frame X.Ψ r → ℂ) (h3 : thp ∈ X.SSgt F 0) (h30 : ∃ x ∈ X.dom, thp x ≠ 0) :
    ∃ (Xa : ArchInM X) (hN : Xa.N = N) (k0 : Fin N), Xa.L = L ∧ Xa.Fp = F ∧ Xa.T = T ∧ Xa.c1 = 1 ∧
      (∀ a, Xa.w a = w (Fin.cast hN a)) ∧ Xa.i * (Xa.g0 / 2) = 1 ∧ (∀ x, Xa.et x * Xa.th1 x = w k0 x ^ 2) ∧
      GlobalTheory.Shares.Margins X Xa := by sorry
