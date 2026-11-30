-- Prove2me | Theorems.hex_70.hex_56.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_form_update_smul
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.form_update_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:25.597142+00:00
-- url     : https://prove2.me/theorems/7056e9cd-5fe3-5cee-b43e-744e85bb779f
-- title:
--   Rel Sub: form update smul
-- statement:
--   The Rel Sub construction uses the form update smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L245-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L245-L249

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.form_update_smul {a : ℕ} (y₀ : A) (x : Fin a → A) (i : Fin a) (c : K) (u : A) :
    form K y₀ (Function.update x i (c • u)) = c • form K y₀ (Function.update x i u) := by sorry
