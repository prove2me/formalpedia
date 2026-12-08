-- Prove2me | Theorems.hex_cb.hex_bf.Thm_GlobalTheory_RouteCompare_besCols_toFin
-- name    : GlobalTheory.RouteCompare.besCols_toFin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T03:08:48.911884+00:00
-- url     : https://prove2.me/theorems/cbbfed7e-db22-5015-a027-2c13e3382c3c
-- title:
--   Route Compare: bes Cols to Fin
-- statement:
--   The Route Compare construction uses the bes Cols to Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsStepVecOfIff.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsStepVecOfIff.lean#L62-L64

import Mathlib
import Definitions.hex_a0.hex_b2.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_DoubledUnramifiedFrames
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsStepVecOfIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel IsLocalRing
open GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.StepData (XIx Ix latOf box LatFrame)
open GlobalTheory.LocMod (GAt PinGBy ofSplit MovedTo)
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (CharUnramAt)
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastPair lastKer)
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedLocalFrameSequences (IsFockOver StepsAll vec atW IsMoved InAt InvOnUnits IsBesFrame IsJacFrame FrameMapsPrefix jacLat ptBF ptFB)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RouteCompare
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}

theorem GlobalTheory.RouteCompare.besCols_toFin {p : SplitPt D k} {ρ : ℕ} (B : BesLev D ρ) (s : k) (α : GlobalTheory.LocMod.Frame k B.A.rank n)
    (β : GlobalTheory.LocMod.Frame k B.V.rank (n ⊕ Fin c)) :
    BesCols B (ofSplit p).xi s (toFin p _ α) (toFin p _ β) ↔ (ofSplit p).IsBesFrame B s α β := by sorry
