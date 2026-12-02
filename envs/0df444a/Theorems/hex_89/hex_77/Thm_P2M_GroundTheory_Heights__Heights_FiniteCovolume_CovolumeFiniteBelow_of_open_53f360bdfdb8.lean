-- Prove2me | Theorems.hex_89.hex_77.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CovolumeFiniteBelow_of_open_53f360bdfdb8
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_CovolumeFiniteBelow_of_open_53f360bdfdb8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T14:31:21.046388+00:00
-- url     : https://prove2.me/theorems/897776ad-1f7b-51bb-8fae-4510af8ede5d
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Covolume Finite Below of open 53f360bdfdb8: P2 M Ground Theory Heights  Heights Finite Covolume Covolume Finite Below of open 53f360bdfdb8
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Covolume Finite Below of open 53f360bdfdb8 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Covolume Finite Below of open 53f360bdfdb8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/OfUnfolding.lean#L161-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/OfUnfolding.lean#L161-L170

import Mathlib
import Definitions.hex_c1.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Assembly
import Definitions.hex_c3.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PReducedBasisBound
import Definitions.hex_35.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchCovolumeBound
import Definitions.hex_d7.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PCoordEmbedBasis
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PIntegralFormCovolume
import Definitions.hex_e8.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PTraceHermNondegenerate
import Definitions.hex_eb.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualLatticeMultiple
import Definitions.hex_88.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PCoordLatticeFullRank
import Definitions.hex_0d.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMajorantTransport
import Definitions.hex_e3.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PComplementExtension
import Definitions.hex_e2.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineNormalForm
import Definitions.hex_1c.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PComplementLattice
import Definitions.hex_f7.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldAlongSubgroup
import Definitions.hex_93.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PHaarParabolicCoordinates
import Definitions.hex_01.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PStabilizerCovolume
import Definitions.hex_f1.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLatticePointsBelowFinite
import Definitions.hex_a6.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchimedeanUnitaryEquiv
import Definitions.hex_5c.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PAdelicLatticeDictionary
import Definitions.hex_81.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDoubleCosetCovolume
import Definitions.hex_e5.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_OfUnfolding
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_3c.hex_09.Thm_P2M_UpperTheory_Reformulated_B_CoerciveOfPositiveDefinite_exists_coercive_of_posDef__05ec9a5f4d38
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_9c.hex_51.Thm_P2M_UpperTheory_Reformulated_B_Gub1_proof__5e3557ef2b02
import Theorems.hex_cb.hex_f6.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux1__94f92b22043b
import Theorems.hex_d9.hex_12.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux2__09dfafc3a222
import Theorems.hex_fd.hex_39.Thm_P2M_UpperTheory_Reformulated_B_Qh34_infiniteTrace_algebraMap__e3e49869e150
import Theorems.hex_53.hex_e6.Thm_P2M_UpperTheory_Reformulated_B_Qm7_exists_common_multiple__e387a76b269a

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
variable
    (hAU : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), ArchUnimodular.Statement h v)
    (hMS : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), MajorantStabCompact.Statement h v)
    (hLS : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), LineStabHaar.Statement h v)
    (hSD : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W) (x₀ w₀ : W)
      (h' : HermitianForm F E (hypComplement h x₀ w₀)) (m : ℕ)
      (v' : Basis (Fin m) E (hypComplement h x₀ w₀)),
      SemidirectCovering.Statement (vecFixGroup h v x₀) (archUnitary h' v') (unipRadical h v x₀))
    (hSL : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), StabilizerLevi.Statement h v)
    (hUM : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), UnipotentModulus.Statement h v)
    (hUC : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), UnipotentCocompact.Statement h v)
    (hCL : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W), CongruenceLift.Statement h)
include hAU hMS hLS hSD hSL hUM hUC hCL

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_CovolumeFiniteBelow_of_open_53f360bdfdb8 (N : ℕ) : CovolumeFiniteBelow.{u} F E N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«CovolumeFiniteBelow».«of_open» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_CovolumeFiniteBelow_of_open_53f360bdfdb8
