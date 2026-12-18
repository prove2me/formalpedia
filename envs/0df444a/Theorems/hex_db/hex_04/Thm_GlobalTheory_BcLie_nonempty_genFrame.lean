-- Prove2me | Theorems.hex_db.hex_04.Thm_GlobalTheory_BcLie_nonempty_genFrame
-- name    : GlobalTheory.BcLie.nonempty_genFrame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T06:43:52.446331+00:00
-- url     : https://prove2.me/theorems/db04bfcf-d90e-5258-9639-50812bdd8766
-- title:
--   Bc Lie: nonempty gen Frame
-- statement:
--   The Bc Lie construction uses the nonempty gen Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/NonemptyBunModel.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/NonemptyBunModel.lean#L49-L58

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsIsMapToFn
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_44.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleExistsArithmeticVarietyAltAlt
import Definitions.hex_e5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimEqDimGrAdd
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_9c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeComparisonRootMetrics
import Definitions.hex_6d.hex_27.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsTrueModelOver
import Definitions.hex_46.hex_17.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsVectorBundleGluing
import Definitions.hex_7a.hex_95.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericChart
import Definitions.hex_93.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericChartNorm
import Definitions.hex_d0.hex_8f.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericValuation
import Definitions.hex_2f.hex_da.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericIntegral
import Definitions.hex_bc.hex_f1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsGradedSectionFlag
import Definitions.hex_1e.hex_4f.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisor
import Definitions.hex_2a.hex_62.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisorMetric
import Definitions.hex_c4.hex_d8.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisorAlt
import Definitions.hex_c4.hex_cc.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCompactVectorBundle
import Definitions.hex_cb.hex_1f.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagConnectionAdapted
import Definitions.hex_c7.hex_49.Def_Development_AutomorphicArithmetic_DivisorFrames_IsPullbackOfUniquePoints
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCompactTriangularOver
import Definitions.hex_40.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagPolynomialDimension
import Definitions.hex_a4.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericFrameTrueModel
import Definitions.hex_87.hex_6f.Def_Development_AutomorphicArithmetic_DivisorFrames_SmoothFrameGeneric
import Definitions.hex_20.hex_04.Def_Development_AutomorphicArithmetic_DivisorFrames_EmbeddingBijectiveMultiplicity
import Definitions.hex_d5.hex_13.Def_Development_AutomorphicArithmetic_DivisorFrames_EigenvarietyOverFrame
import Definitions.hex_43.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_EigenvarietyOverFrameAlt
import Definitions.hex_ae.hex_8e.Def_Development_AutomorphicArithmetic_LocalEmbeddings_NonemptyBunModel
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.VB GlobalTheory.TangentOrigin GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.BcLie GlobalTheory.CovTest GlobalTheory.Mean4O GlobalTheory.Cartier GlobalTheory.TrueCx
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BcLie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F}
omit [NumberField F]

theorem GlobalTheory.BcLie.nonempty_genFrame {O : Type} [CommRing O] {β : O →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {Y : Var F}
    {ρ : Y.X ⟶ gen Z} (hρ : ρ ≫ genStr Z ≫ spMap e.toRingHom = Y.str) : Nonempty (GenFrame e ρ) := by sorry
