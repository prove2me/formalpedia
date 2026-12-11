-- Prove2me | Theorems.hex_a0.hex_51.Thm_P2M_GlobalTheory_FinPl_OrbitCoset_mem_congGrp_iff__54aa3f2a2805
-- name    : P2M_GlobalTheory_FinPl_OrbitCoset_mem_congGrp_iff__54aa3f2a2805
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T21:45:45.634622+00:00
-- url     : https://prove2.me/theorems/a051c95f-ba49-5f77-ba6e-452f32be2fbb
-- title:
--   P2 M Global Theory Fin Pl Orbit Coset mem cong Grp iff  54aa3f2a2805: P2 M Global Theory Fin Pl Orbit Coset mem cong Grp iff  54aa3f2a2805
-- statement:
--   The P2 M Global Theory Fin Pl Orbit Coset mem cong Grp iff  54aa3f2a2805 construction uses the P2 M Global Theory Fin Pl Orbit Coset mem cong Grp iff  54aa3f2a2805 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselUnfoldingOrbitMemParabolicMulStabiliser.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselUnfoldingOrbitMemParabolicMulStabiliser.lean#L20-L24

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_5f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMulVecMemAdeleIdealSupportedOnPlaces
import Definitions.hex_74.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingOrbitMemParabolicMulStabiliser
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
open GlobalTheory.FinPl
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.OrbitCoset
variable {D : D7}

theorem P2M_GlobalTheory_FinPl_OrbitCoset_mem_congGrp_iff__54aa3f2a2805 (V : HSp D) (I : Ideal (AE D)) (g : GA D V) :
    g ∈ congGrp V I ↔ (mt V g).map (Ideal.Quotient.mk I) = 1 := by sorry

alias «GlobalTheory».«FinPl».«OrbitCoset».«mem_congGrp_iff'» := P2M_GlobalTheory_FinPl_OrbitCoset_mem_congGrp_iff__54aa3f2a2805
