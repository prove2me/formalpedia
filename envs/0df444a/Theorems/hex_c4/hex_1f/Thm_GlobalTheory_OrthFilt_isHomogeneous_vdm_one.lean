-- Prove2me | Theorems.hex_c4.hex_1f.Thm_GlobalTheory_OrthFilt_isHomogeneous_vdm_one
-- name    : GlobalTheory.OrthFilt.isHomogeneous_vdm_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:30:11.894649+00:00
-- url     : https://prove2.me/theorems/c41f16dc-524e-5ab1-924b-2e2ec01b6ecf
-- title:
--   Orth Filt: is Homogeneous vdm one
-- statement:
--   The Orth Filt construction uses the is Homogeneous vdm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTermFormula.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTermFormula.lean#L41-L45

import Mathlib
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedRankOne
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_83.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnRegularFlagged
import Definitions.hex_45.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyBundleMapSetup
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyValueUniqueStatement
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDescendsSameValueStatement
import Definitions.hex_92.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFlagValuePreservedStatement
import Definitions.hex_33.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDualMetricIsometricStatement
import Definitions.hex_fd.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagValuePullbackCoverStatement
import Definitions.hex_02.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernPushForwardStatement
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernHeightStatement
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernCoverChainStatement
import Definitions.hex_79.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackStatement
import Definitions.hex_4a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricFlagIsometryStatement
import Definitions.hex_69.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalEmbeddingAdaptedFlagStatement
import Definitions.hex_e5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericMapToModuliBaseStatement
import Definitions.hex_c6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenMetricComparisonNormalBaseStatement
import Definitions.hex_b6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenMetricIsometryNormalBaseStatement
import Definitions.hex_17.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionLineAdelesStatement
import Definitions.hex_95.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTermFormula
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.MixDens GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Published
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OrthFilt
open GlobalTheory.FlagFibre (Low)

theorem GlobalTheory.OrthFilt.isHomogeneous_vdm_one {κ : Type} {g : ℕ} (f : Fin g → κ) :
    (∏ i : Fin g, ∏ i' ∈ Finset.Ioi i, (MvPolynomial.X (f i') - MvPolynomial.X (f i) : MvPolynomial κ ℝ)).IsHomogeneous
      (g.choose 2) := by sorry
