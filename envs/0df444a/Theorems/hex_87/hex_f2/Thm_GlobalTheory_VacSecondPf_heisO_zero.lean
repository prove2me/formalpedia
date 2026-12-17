-- Prove2me | Theorems.hex_87.hex_f2.Thm_GlobalTheory_VacSecondPf_heisO_zero
-- name    : GlobalTheory.VacSecondPf.heisO_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:34:11.42183+00:00
-- url     : https://prove2.me/theorems/87f24dbe-8dcf-502e-a6cf-f876091e563c
-- title:
--   Vac Second Pf: heis O zero
-- statement:
--   The Vac Second Pf construction uses the heis O zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SecondFlatMapVacuumTranslateIsVacuum.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SecondFlatMapVacuumTranslateIsVacuum.lean#L35-L37

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_23.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsSatisfyFlatLawsFinitePlacesStatement
import Definitions.hex_1c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsHeisenbergTranslationLawStatement
import Definitions.hex_8c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatMapSupportProofStatement
import Definitions.hex_61.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumIffPlacewiseStatement
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondFlatMapVacuumTranslateIsVacuum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1d.hex_4a.Thm_GlobalTheory_FinPl_SuppShift_heisO_zero
import Theorems.hex_62.hex_d9.Thm_GlobalTheory_OrientedHeis_heisO_zero
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_4c.hex_f7.Thm_GlobalTheory_UnipZero_heisO_zero
import Theorems.hex_22.hex_10.Thm_GlobalTheory_VacLoc_heisO_zero
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
open GlobalTheory.FinPl
open GlobalTheory GlobalTheory.VacSecondPf
variable {D : D7}

theorem GlobalTheory.VacSecondPf.heisO_zero (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (f : WO S T → ℂ) : heisO ψ S T 0 f = f := by sorry
