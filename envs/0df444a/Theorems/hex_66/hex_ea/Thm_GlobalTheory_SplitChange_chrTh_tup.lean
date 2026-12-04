-- Prove2me | Theorems.hex_66.hex_ea.Thm_GlobalTheory_SplitChange_chrTh_tup
-- name    : GlobalTheory.SplitChange.chrTh_tup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:36:37.566491+00:00
-- url     : https://prove2.me/theorems/66ea1403-d943-5ce6-8299-50eca4a48c45
-- title:
--   Split Change: chr Th tup
-- statement:
--   The Split Change construction uses the chr Th tup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChangeOfSplittingPair.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChangeOfSplittingPair.lean#L60-L63

import Mathlib
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_a0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTwistHeckeCharacters
import Definitions.hex_ba.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChangeOfSplittingPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum Formalism.IndefR.Lift
noncomputable section
open GlobalTheory GlobalTheory.SplitChange
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D} {χV χW ν : (AE D)ˣ →* Circle}
  {om om' : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}

theorem GlobalTheory.SplitChange.chrTh_tup {C : Type*} [CommGroup C] (μ : ℕ → C) (η ν : C) (j : ℕ) :
    chrTh (tup μ ν) η j = ((chrTh μ η j).1 * ν, (chrTh μ η j).2 * ν) := by sorry
