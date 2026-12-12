-- Prove2me | Theorems.hex_4d.hex_e6.Thm_GlobalTheory_FinPl_TLastAll_combAt_fin
-- name    : GlobalTheory.FinPl.TLastAll.combAt_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:40:30.96127+00:00
-- url     : https://prove2.me/theorems/4de63839-e4d2-53f9-8c74-d4cf300f9050
-- title:
--   TLast All: comb At fin
-- statement:
--   The TLast All construction uses the comb At fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelPrimeLawLastTwoStepsAllTuples.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelPrimeLawLastTwoStepsAllTuples.lean#L25-L29

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_2b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DataAsCombinationsAtSplitPlacesProofStatement
import Definitions.hex_15.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapPreservesVacuumProofStatement
import Definitions.hex_ec.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiVacuumOperatorZeroOrLeftInvertibleStatement
import Definitions.hex_c9.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumAtSplitPlacesProofStatement
import Definitions.hex_54.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawCombinationsOperatorDatumStatement
import Definitions.hex_bb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDoubleLiftAdditiveStatement
import Definitions.hex_d6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallPairPairingAllGluedPlacesProofStatement
import Definitions.hex_cc.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastKernelDatumInLastLineFrameAtLevelPrimeStatement
import Definitions.hex_6d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawLastStageCharsUnramifiedAtLevelPrimeStatement
import Definitions.hex_fa.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedOperatorsBijectiveAtPlacesStatement
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BilinearVacuumCentralCharacter
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatTensorIndicatorCharacterFacts
import Definitions.hex_0f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeLawLastTwoStepsAllTuples
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (CharUnramAt)
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.TLastAll

theorem GlobalTheory.FinPl.TLastAll.combAt_fin {D : D7} {P : Pl D → Prop} {S T : HSp D} {c : WO S T →₀ ℂ} (h : CombAt P c) : IsFinComb c := by sorry
