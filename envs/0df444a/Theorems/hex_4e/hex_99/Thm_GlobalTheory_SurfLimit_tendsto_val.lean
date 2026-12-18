-- Prove2me | Theorems.hex_4e.hex_99.Thm_GlobalTheory_SurfLimit_tendsto_val
-- name    : GlobalTheory.SurfLimit.tendsto_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T07:02:33.147341+00:00
-- url     : https://prove2.me/theorems/4e996796-8b5c-5f6f-89a9-ccc2c3cc03b8
-- title:
--   Surf Limit: tendsto val
-- statement:
--   The Surf Limit construction uses the tendsto val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanValueLimitDegree.lean#L125-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanValueLimitDegree.lean#L125-L165

import Mathlib
import Definitions.hex_66.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalFlagBundleExistsStatement
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_a8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyValueUnique
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSectionLiftsMetric
import Definitions.hex_c2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularCoverDegreeOmega
import Definitions.hex_36.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCh2Deg
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHodgeCh2Omega
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullRegCoverIsCInf
import Definitions.hex_ee.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagValueSecondChernDegreeStatement
import Definitions.hex_71.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexDegreeEqDeterminantStatement
import Definitions.hex_1a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionLimitStatement
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineFamilyConvergenceStatement
import Definitions.hex_70.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalBaseCharZeroSectionsStatement
import Definitions.hex_26.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricPullbackPolarizedStatement
import Definitions.hex_0e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricFamilyLimitStatement
import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_e5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanValueLimitDegree
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_b9.hex_3a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_SameJet_val
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_0b.hex_08.Thm_GlobalTheory_ZH_PsiForm_tendsto_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.MetFam GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.CxPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SurfLimit

theorem GlobalTheory.SurfLimit.tendsto_val : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → RegularAlteration → ∀ r : ℝ, Ch2Const r → OnObj fun _ O _ _ _ _ => ∀ c (M : DRBase O c) (I : M.Emb) (z : M.B), I.Good z 0 → CharZero (M.B.residueField z) → Tendsto (fun R => M.val R z 0) atTop (𝓝 (r * (M.deg z 1 : ℝ))) := by sorry
