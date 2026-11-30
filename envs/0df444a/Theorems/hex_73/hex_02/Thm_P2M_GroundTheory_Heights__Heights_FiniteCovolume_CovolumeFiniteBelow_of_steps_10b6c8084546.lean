-- Prove2me | Theorems.hex_73.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CovolumeFiniteBelow_of_steps_10b6c8084546
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_CovolumeFiniteBelow_of_steps_10b6c8084546
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:18.243162+00:00
-- url     : https://prove2.me/theorems/7302fdb9-6637-4a2d-84e4-864ca24bd3c2
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Covolume Finite Below of steps 10b6c8084546: P2 M Ground Theory Heights  Heights Finite Covolume Covolume Finite Below of steps 10b6c8084546
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Covolume Finite Below of steps 10b6c8084546 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Covolume Finite Below of steps 10b6c8084546 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/Assembly.lean#L305-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/Assembly.lean#L305-L335

import Mathlib
import Definitions.hex_83.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PAdaptedReduction
import Definitions.hex_15.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PAdelicCovolumeFinite
import Definitions.hex_38.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchInvariant
import Definitions.hex_75.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchLatticeDiscrete
import Definitions.hex_41.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArithmeticCovolumeFinite
import Definitions.hex_39.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PBoundedGenerators
import Definitions.hex_34.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PBoundedIndexSubgroupsFinite
import Definitions.hex_ba.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PBoundedInverseCompact
import Definitions.hex_a1.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PCoeffLatticeBasis
import Definitions.hex_e1.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PComplementForm
import Definitions.hex_56.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PCongruenceUnitsFiniteIndex
import Definitions.hex_75.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDiscreteFundamentalDomain
import Definitions.hex_27.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PEigenReflection
import Definitions.hex_c3.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PEigenReflectionMaps
import Definitions.hex_7b.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PEigenspacesOrthogonal
import Definitions.hex_9e.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PGramAtData
import Definitions.hex_25.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PGramDetermines
import Definitions.hex_83.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PHermAtPlace
import Definitions.hex_1b.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PHyperbolicPairTransitive
import Definitions.hex_c1.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PIdealClassesFinite
import Definitions.hex_78.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PIndexLeDet
import Definitions.hex_81.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PIntegerSmallAtPlaces
import Definitions.hex_0d.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PIntegralFamilyBound
import Definitions.hex_56.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PIsotropicScaling
import Definitions.hex_ca.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PIsotropicSplit
import Definitions.hex_c0.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PKTransitive
import Definitions.hex_8f.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLatticeOrbitsFinite
import Definitions.hex_e4.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLenCauchySchwarz
import Definitions.hex_9c.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLenSq
import Definitions.hex_9b.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineCoeffsFG
import Definitions.hex_23.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineIndexCoeffs
import Definitions.hex_93.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineIndexNeZero
import Definitions.hex_ce.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLinePairOrbitsFinite
import Definitions.hex_b7.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMahlerCompactness
import Definitions.hex_bf.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMajorantBound
import Definitions.hex_42.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMajorantExists
import Definitions.hex_1a.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMinkowskiVolumeForm
import Definitions.hex_f8.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PParabolicDecomposition
import Definitions.hex_b8.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PPhaseOnMinus
import Definitions.hex_97.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PScalingLaw
import Definitions.hex_c9.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PShortestVectorIndex
import Definitions.hex_5a.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PShortVectorIsotropic
import Definitions.hex_a1.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PTorusIntegralHomogeneous
import Definitions.hex_29.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldingIntegral
import Definitions.hex_ff.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldingTorus
import Definitions.hex_08.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldOrbit
import Definitions.hex_1c.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PVecAtNeZero
import Definitions.hex_ea.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PVectorOrbitsFinite
import Definitions.hex_ee.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PVolumeFormIntComb
import Definitions.hex_f6.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PWeightedIndexBound
import Definitions.hex_c8.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PWeightedLenSmul
import Definitions.hex_bf.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PWeightedNormSq
import Definitions.hex_9c.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PWeightedSpaceDim
import Definitions.hex_94.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PWeightPos
import Definitions.hex_49.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PWittPartner
import Definitions.hex_c1.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Assembly
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_9c.hex_51.Thm_P2M_UpperTheory_Reformulated_B_Gub1_proof__5e3557ef2b02

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology MeasureTheory IsDedekindDomain
open scoped Pointwise ComplexOrder ENNReal NumberField.AdeleRing
noncomputable section
universe u
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_CovolumeFiniteBelow_of_steps_10b6c8084546 (hR : ReducedBasisBound.Statement)
    (hA : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), ArchCovolumeBound.Statement h v)
    (hT : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), MajorantTransport.Statement h v)
    (hCE : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W), ComplementExtension.Statement h)
    (hLN : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W), LineNormalForm.Statement h)
    (hCL : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W), ComplementLattice.Statement h)
    (hUA : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W) (M : Majorant h v),
      UnfoldAlongSubgroup.Statement (archUnitary h v) ((InfinitePlace E → ℂ) × M.stab))
    (hHP : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W),
      HaarParabolicCoordinates.Statement h v)
    (hSC : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W),
      CovolumeFiniteBelow.{u} F E (finrank E W) → StabilizerCovolumeFinite.Statement h v)
    (hPB : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W),
      LatticePointsBelowFinite.Statement h v)
    (N : ℕ) : CovolumeFiniteBelow.{u} F E N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«CovolumeFiniteBelow».«of_steps» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_CovolumeFiniteBelow_of_steps_10b6c8084546
