-- Prove2me | Theorems.hex_59.hex_9c.Thm_P2M_GlobalTheory_FinPl_DatumBack_isSBHalf_add__d45a762be697
-- name    : P2M_GlobalTheory_FinPl_DatumBack_isSBHalf_add__d45a762be697
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:26:01.878629+00:00
-- url     : https://prove2.me/theorems/599c7964-0f84-58a8-afbe-66a0cb1335f2
-- title:
--   P2 M Global Theory Fin Pl Datum Back is SBHalf add  d45a762be697: P2 M Global Theory Fin Pl Datum Back is SBHalf add  d45a762be697
-- statement:
--   The P2 M Global Theory Fin Pl Datum Back is SBHalf add  d45a762be697 construction uses the P2 M Global Theory Fin Pl Datum Back is SBHalf add  d45a762be697 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDatumCarriedBackToBaseVacuum.lean#L176-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDatumCarriedBackToBaseVacuum.lean#L176-L192

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_47.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUnique
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_ba.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.DatumBack
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.FinPl.OverProof GlobalTheory.FinPl.LatMem

theorem P2M_GlobalTheory_FinPl_DatumBack_isSBHalf_add__d45a762be697 {D : D7} {S T : HSp D} {e : AE D} {Λ : AddSubgroup (WO S T)} {f g : WO S T → ℂ}
    (hf : IsSBHalf e Λ f) (hg : IsSBHalf e Λ g) : IsSBHalf e Λ (f + g) := by sorry

alias «GlobalTheory».«FinPl».«DatumBack».«isSBHalf_add'» := P2M_GlobalTheory_FinPl_DatumBack_isSBHalf_add__d45a762be697
