-- Prove2me | Theorems.hex_9a.hex_9c.Thm_GlobalTheory_CompanionTheory_RgBase_ScalFib_factor_eq
-- name    : GlobalTheory.CompanionTheory.RgBase.ScalFib.factor_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:56.674771+00:00
-- url     : https://prove2.me/theorems/9a9cc19c-80fa-5cd8-b4ab-26e26764372e
-- title:
--   Scal Fib: factor eq
-- statement:
--   The Scal Fib construction uses the factor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarFibrationFormula.lean#L53-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarFibrationFormula.lean#L53-L68

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_35.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFibreMeasureLocal
import Definitions.hex_c0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanBinaryGramDensity
import Definitions.hex_83.hex_c8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneFiberMeasureBlockExtension
import Definitions.hex_80.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarFibrationFormula
import Theorems.hex_7e.hex_d5.Thm_Formalism_LogVandermondeBounds_StandardLattice_factor_eq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_b0.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_factor_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgBase GlobalTheory.CompanionTheory.RgBase.ScalFib
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
variable [LocallyCompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

theorem GlobalTheory.CompanionTheory.RgBase.ScalFib.factor_eq (κ : Measure A) [κ.IsAddHaarMeasure] (S : A ≃ₜ+ A) (x x' : Aˣ)
    (hS : ∀ a, S ((x' : A) * a) = (x : A) * S a) {a c : ℝ≥0}
    (ha : κ.map (fun y => (x : A) * y) = a • κ)
    (hc : κ.map (fun y => ((x' : A) * x) * y) = (c * c) • κ) : a = c := by sorry
