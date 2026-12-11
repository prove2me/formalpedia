-- Prove2me | Theorems.hex_d4.hex_e5.Thm_GlobalTheory_LastSeeSawDatum_comb_smul_fun
-- name    : GlobalTheory.LastSeeSawDatum.comb_smul_fun
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T15:39:15.881482+00:00
-- url     : https://prove2.me/theorems/d4e53a8a-310a-58d4-9610-de809a9b3a44
-- title:
--   Last See Saw Datum: comb smul fun
-- statement:
--   The Last See Saw Datum construction uses the comb smul fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastSeeSawDatumExistsAtLevelPrimePlace.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastSeeSawDatumExistsAtLevelPrimePlace.lean#L84-L88

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_d2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuumStatement
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SliceAlongLineDatumOverVacuumSplitPlaceStatement
import Definitions.hex_4a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeesawDatumEqLatticePairOverVacuumStatement
import Definitions.hex_cd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumExistsAtLevelPrimePlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
open GlobalTheory GlobalTheory.LastSeeSawDatum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {S T : HSp D} {LS : Lat S} {LT : Lat T} {P : Pl D → Prop}

theorem GlobalTheory.LastSeeSawDatum.comb_smul_fun (c : WO S T →₀ ℂ) (r : ℂ) (f : WO S T → ℂ) :
    comb ψ S T c (r • f) = r • comb ψ S T c f := by sorry
