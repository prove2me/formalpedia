-- Prove2me | Theorems.hex_78.hex_12.Thm_GlobalTheory_SeeSaw_Scale_biComb_smul
-- name    : GlobalTheory.SeeSaw.Scale.biComb_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:54:30.971485+00:00
-- url     : https://prove2.me/theorems/78127eed-4239-593d-8d0f-bc76727b5cd9
-- title:
--   Scale: bi Comb smul
-- statement:
--   The Scale construction uses the bi Comb smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsRealSSmulTwoSmul.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsRealSSmulTwoSmul.lean#L25-L33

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

theorem GlobalTheory.SeeSaw.Scale.biComb_smul (ψ : AddChar (AF D.host.F) ℂ) (A S A' : HSp D) (a : WO A S →₀ ℂ) (a' : WO S A' →₀ ℂ) (c : ℂ)
    (C : WO A S → WO S A' → ℂ) : biComb ψ A S A' a a' (c • C) = c • biComb ψ A S A' a a' C := by sorry
