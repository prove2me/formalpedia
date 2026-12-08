-- Prove2me | Theorems.hex_7c.hex_1a.Thm_GlobalTheory_SeeSaw_Scale_isBiSmooth_smul
-- name    : GlobalTheory.SeeSaw.Scale.isBiSmooth_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:54:32.069753+00:00
-- url     : https://prove2.me/theorems/7c1a0f69-d357-59ea-9ed6-394c77bf9309
-- title:
--   Scale: is Bi Smooth smul
-- statement:
--   The Scale construction uses the is Bi Smooth smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsRealSSmulTwoSmul.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsRealSSmulTwoSmul.lean#L59-L63

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_48.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsRealSSmulTwoSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
noncomputable section
open MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.Scale
variable {D : D7}

theorem GlobalTheory.SeeSaw.Scale.isBiSmooth_smul {A S A' : HSp D} (c : ℂ) {C : WO A S → WO S A' → ℂ} (h : IsBiSmooth C) :
    IsBiSmooth (c • C) := by sorry
