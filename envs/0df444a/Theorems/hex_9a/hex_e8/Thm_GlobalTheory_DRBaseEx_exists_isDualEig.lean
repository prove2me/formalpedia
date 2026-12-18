-- Prove2me | Theorems.hex_9a.hex_e8.Thm_GlobalTheory_DRBaseEx_exists_isDualEig
-- name    : GlobalTheory.DRBaseEx.exists_isDualEig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T06:36:21.545859+00:00
-- url     : https://prove2.me/theorems/9ae85c5e-436c-5260-937e-0f5d4edd795c
-- title:
--   DRBase Ex: exists is Dual Eig
-- statement:
--   The DRBase Ex construction uses the exists is Dual Eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDualEigOfHasDual.lean#L327-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDualEigOfHasDual.lean#L327-L331

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_e4.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteCurveArithModelClosure
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_d2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalChartSectionBound
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementExists
import Definitions.hex_8c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LettersEquivFin
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_c7.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentEquiv
import Definitions.hex_8f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDeterminantIso
import Definitions.hex_b7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatChartTop
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyConnectedComponentGenericFibre
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentUniquePointEachFlag
import Definitions.hex_42.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointOverGeometricBasePoint
import Definitions.hex_04.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocally
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDualEigOfHasDual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.ShFam GlobalTheory.VB GlobalTheory.CxPts GlobalTheory.Toroidal Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.Points
open GlobalTheory.LieVB (omega unitSec dUnit)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DRBaseEx
open Matrix GlobalTheory.HermFrame
open GlobalTheory.Twist (resM resM_resM resM_self)
open scoped ComplexOrder ContDiff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l}
  {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l}
variable {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)}
variable (G : ∀ σ', EigMet Z σ') {n : ℕ}
variable {G}

theorem GlobalTheory.DRBaseEx.exists_isDualEig [SmoothOfRelativeDimension Dw.dim (genStr Z)] (hV : IsVB (omega Z.t.G) n)
    (hc : GlobalTheory.ArLieBase.EigConj Z G) (hG : ∀ σ', (G σ').SmoothOn (manifold Z σ') Set.univ) :
    ∃ h : VMetric Z.s (omega Z.t.G) n, h.IsCInf ∧ IsDualEig G h := by sorry
