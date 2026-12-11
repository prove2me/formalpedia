-- Prove2me | Theorems.hex_d2.hex_40.Thm_P2M_GlobalTheory_FinPl_OrbitCoset_emb_mem_grpAt__d5f4099b9130
-- name    : P2M_GlobalTheory_FinPl_OrbitCoset_emb_mem_grpAt__d5f4099b9130
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T21:45:25.483713+00:00
-- url     : https://prove2.me/theorems/d2408354-0e77-569b-96ac-54e9238fcd29
-- title:
--   P2 M Global Theory Fin Pl Orbit Coset emb mem grp At  d5f4099b9130: P2 M Global Theory Fin Pl Orbit Coset emb mem grp At  d5f4099b9130
-- statement:
--   The P2 M Global Theory Fin Pl Orbit Coset emb mem grp At  d5f4099b9130 construction uses the P2 M Global Theory Fin Pl Orbit Coset emb mem grp At  d5f4099b9130 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselUnfoldingOrbitMemParabolicMulStabiliser.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselUnfoldingOrbitMemParabolicMulStabiliser.lean#L43-L53

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_5f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMulVecMemAdeleIdealSupportedOnPlaces
import Definitions.hex_74.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingOrbitMemParabolicMulStabiliser
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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

theorem P2M_GlobalTheory_FinPl_OrbitCoset_emb_mem_grpAt__d5f4099b9130 {S A B : HSp D} (o : OrthDec S A B) {P : Pl D → Prop} {a : GA D A} (ha : a ∈ grpAt A P) :
    o.emb (a, 1) ∈ grpAt S P := by sorry

alias «GlobalTheory».«FinPl».«OrbitCoset».«emb_mem_grpAt'» := P2M_GlobalTheory_FinPl_OrbitCoset_emb_mem_grpAt__d5f4099b9130
