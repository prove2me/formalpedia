-- Prove2me | Theorems.hex_9a.hex_0e.Thm_GlobalTheory_LastTAllPf_biVac_biComb_off
-- name    : GlobalTheory.LastTAllPf.biVac_biComb_off
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T06:54:51.452346+00:00
-- url     : https://prove2.me/theorems/9a0e71fb-7027-597f-9604-9326631e52b4
-- title:
--   Last TAll Pf: bi Vac bi Comb off
-- statement:
--   The Last TAll Pf construction uses the bi Vac bi Comb off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastSeeSawDatumAtSplitPlacesProof.lean#L56-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastSeeSawDatumAtSplitPlacesProof.lean#L56-L82

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_fb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumExistsAtLevelPrimePlaceStatement
import Definitions.hex_fa.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceChangeBaseVacuumHeisenbergCombinationStatement
import Definitions.hex_2b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DataAsCombinationsAtSplitPlacesProofStatement
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_b2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiCombEqLOpROp
import Definitions.hex_b4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaConstMul
import Definitions.hex_42.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunOConstMul
import Definitions.hex_57.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumAtSplitPlacesProof
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LastTAllPf
variable {D : D7}

theorem GlobalTheory.LastTAllPf.biVac_biComb_off {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {A S A' : HSp D} {LA : Lat A}
    {LS : Lat S} {LA' : Lat A'} {Q P' : Pl D → Prop} (hd : ∀ x, Q x → ¬ P' x) {d : WO A S →₀ ℂ} {d' : WO S A' →₀ ℂ}
    (hd1 : CombAt Q d) (hd2 : CombAt Q d') {Y : WO A S → WO S A' → ℂ} (hY : BiVacAt ψ LA LS LA' P' Y) :
    BiVacAt ψ LA LS LA' P' (biComb ψ A S A' d d' Y) := by sorry
