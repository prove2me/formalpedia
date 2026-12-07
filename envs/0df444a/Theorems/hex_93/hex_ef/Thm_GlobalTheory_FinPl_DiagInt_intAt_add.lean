-- Prove2me | Theorems.hex_93.hex_ef.Thm_GlobalTheory_FinPl_DiagInt_intAt_add
-- name    : GlobalTheory.FinPl.DiagInt.intAt_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:19:29.547562+00:00
-- url     : https://prove2.me/theorems/93eff2ed-f85d-5b13-9ec4-3eb0604e1066
-- title:
--   Diag Int: int At add
-- statement:
--   The Diag Int construction uses the int At add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DiagonalAdelicEntriesCongrOneOfRatiosAtPlace.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DiagonalAdelicEntriesCongrOneOfRatiosAtPlace.lean#L26-L28

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a9.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiagonalAdelicEntriesCongrOneOfRatiosAtPlace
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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.DiagInt

theorem GlobalTheory.FinPl.DiagInt.intAt_add {D : D7} {v : Pl D} {a b : AE D} (ha : a ∈ intAt D (· = v)) (hb : b ∈ intAt D (· = v)) :
    a + b ∈ intAt D (· = v) := by sorry
