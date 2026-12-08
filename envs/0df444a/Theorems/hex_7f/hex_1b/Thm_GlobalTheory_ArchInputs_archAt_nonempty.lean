-- Prove2me | Theorems.hex_7f.hex_1b.Thm_GlobalTheory_ArchInputs_archAt_nonempty
-- name    : GlobalTheory.ArchInputs.archAt_nonempty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:08:57.299652+00:00
-- url     : https://prove2.me/theorems/7f1b6a7b-e01d-5afc-8229-15ecf76e6de6
-- title:
--   Arch Inputs: arch At nonempty
-- statement:
--   The Arch Inputs construction uses the arch At nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ValAtAlgebraMap.lean#L278-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ValAtAlgebraMap.lean#L278-L430

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_29.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_JInjRdOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_c5.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CurvNumStatementPf
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunWeightDom
import Definitions.hex_4c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MarginsOfGaps
import Definitions.hex_3c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBaseEmbeddingReadingForms
import Definitions.hex_67.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsHomogeneousAevalEqZero
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemSpanCuspReadingsIffComponents
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ComponentModelWeightDimensionDictionary
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ValAtAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
noncomputable section
open GlobalTheory GlobalTheory.ArchInputs

theorem GlobalTheory.ArchInputs.archAt_nonempty : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CR CT : ℝ) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ) (CRm c : ℝ) (N : ℕ) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (i : ℕ) (et : (recB h.toLawsCore).Cusp j (etWt D j i)) (w1 w2 : WeightFamilies.Wt D j) (th1 : (recB h.toLawsCore).Cusp j w1) (th2 : (recB h.toLawsCore).Cusp j w2), FamilyHypotheses.HypPage large₂ (recPJ h j hj) H C2 A2 CR CT ka wL wF Tn nP nW h0 → j < D.R.m → 8 ≤ D.R.r → 0 < c → (Tn : ℝ) * c * g0 D ≤ 1 → 1 ≤ WeightFamilies.RRv D CRm → (D.R.r : ℝ) * (1 + WeightFamilies.c1 D CRm Tn c j / (1 / (2 * (5 : ℝ) ^ 4 * |(NumberField.discr D.host.E : ℝ)| ^ ((1 : ℝ) / D.R.f)))) ≤ 2 * Tn → 2 ≤ WeightFamilies.dimY D j → 0 < i → IsDoubledWeightWithShift wL w1 nW → IsG2 wL wF w2 → (∀ k : (T.U j T.σ₀).Comp, ∀ x ∈ ((T.U j T.σ₀).X k).dom, ∃ a, rdR h j (w a) k x ≠ 0) → (∀ k : (T.U j T.σ₀).Comp, ∃ x ∈ ((T.U j T.σ₀).X k).dom, rdR h j et k x ≠ 0) → (∀ k : (T.U j T.σ₀).Comp, ∃ x ∈ ((T.U j T.σ₀).X k).dom, rdR h j th1 k x ≠ 0) → (∀ k : (T.U j T.σ₀).Comp, ∃ x ∈ ((T.U j T.σ₀).X k).dom, rdR h j th2 k x ≠ 0) → (∀ k : (T.U j T.σ₀).Comp, ∃ G : (recB h.toLawsCore).Cusp j wF, ∃ x ∈ ((T.U j T.σ₀).X k).dom, rdR h j G k x ≠ 0) → (∀ k : (T.U j T.σ₀).Comp, ∃ th K : ℝ, 0 < th ∧ ∀ x ∈ ((T.U j T.σ₀).X k).dom, Real.exp (-(2 * c * ReciprocityTheory.ChartRestriction.G.I2.phiFD ((T.U j T.σ₀).X k) th x)) ≤ K * ∑ i, ((T.U j T.σ₀).X k).pnorm (laR T j wL k) (rdR h j (w i) k) x ^ 2) → (∀ k : (T.U j T.σ₀).Comp, ∃ th K : ℝ, 0 < th ∧ ∀ x ∈ ((T.U j T.σ₀).X k).dom, ((T.U j T.σ₀).X k).pnorm (laR T j (etWt D j i) k) (rdR h j et k) x ^ 2 ≤ K * Real.exp (-(2 * (i : ℝ) * ReciprocityTheory.ChartRestriction.G.I2.phiFD ((T.U j T.σ₀).X k) th x))) → (∀ k : (T.U j T.σ₀).Comp, BasePotentialExistence ((T.U j T.σ₀).X k) (de2W ((T.U j T.σ₀).X k)) D.R.r (1 / (2 * (5 : ℝ) ^ 4 * |(NumberField.discr D.host.E : ℝ)| ^ ((1 : ℝ) / D.R.f)))) → Nonempty (ArchAt h j w wF Tn (WeightFamilies.c1 D CRm Tn c j)) := by sorry
