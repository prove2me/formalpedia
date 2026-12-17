-- Prove2me | Theorems.hex_8b.hex_5a.Thm_GlobalTheory_LieRead_ht_single_eq_stepGrDeg
-- name    : GlobalTheory.LieRead.ht_single_eq_stepGrDeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:25.441206+00:00
-- url     : https://prove2.me/theorems/8b5a596e-b885-5d84-bd71-572502adfd66
-- title:
--   Lie Read: ht single eq step Gr Deg
-- statement:
--   The Lie Read construction uses the ht single eq step Gr Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/HtSingleEqStepGrDeg.lean#L130-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/HtSingleEqStepGrDeg.lean#L130-L205

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_66.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalHomOfAlgebraic
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_75.hex_15.Def_Development_AutomorphicArithmetic_DivisorFrames_IdealNormLogHeight
import Definitions.hex_58.hex_47.Def_Development_AutomorphicArithmetic_DivisorFrames_HeightLogNormFormula
import Definitions.hex_e9.hex_69.Def_Development_AutomorphicArithmetic_DivisorFrames_CoordinateEigenframeEquation
import Definitions.hex_2a.hex_a8.Def_Development_AutomorphicArithmetic_DivisorFrames_LieLogEqIdealSupremum
import Definitions.hex_be.hex_de.Def_Development_AutomorphicArithmetic_DivisorFrames_LieLatticeGenerator
import Definitions.hex_95.hex_3f.Def_Development_AutomorphicArithmetic_DivisorFrames_FibreHermitianEmbedding
import Definitions.hex_59.hex_ce.Def_Development_AutomorphicArithmetic_LocalEmbeddings_HtSingleEqStepGrDeg
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieRead GlobalTheory.ShFam.CoordUniq GlobalTheory.GradedNorm
open scoped ComplexOrder

theorem GlobalTheory.LieRead.ht_single_eq_stepGrDeg {D : D7} (O : Setup D) (x : ToroidalCompactificationData O.s) (y : Pt O.s) (hy : below y.y ∉ genBd O.s.T.Z)
    {K : Type} [Field K] [NumberField K] (F : SemiFib K) (ι : K →+* Qb) (h : HermFam K (Fin F.P₀.g → K))
    (hT : FibTie O y F ι) (hH : F.IsHerm h) (τ : D.host.E →+* ℂ) (i : ℕ) (hi : i < O.S.Dw.mult τ) :
    (adlOf (O.Φ.C _) (metsOf x O.Φ _) (Finsupp.single (ArIn.ind ∅, none, .inl (τ, i)) 1)).ht (basePt O.Φ y) =
      stepGrDeg O F h τ i := by sorry
