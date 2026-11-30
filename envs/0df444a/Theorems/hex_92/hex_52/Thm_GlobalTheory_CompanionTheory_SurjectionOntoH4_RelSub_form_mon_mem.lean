-- Prove2me | Theorems.hex_92.hex_52.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_form_mon_mem
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.form_mon_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:54.427286+00:00
-- url     : https://prove2.me/theorems/92528234-4198-5792-9398-284e05db15d9
-- title:
--   Rel Sub: form mon mem
-- statement:
--   The Rel Sub construction uses the form mon mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L162-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L162-L195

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

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.form_mon_mem (S : Finset (Fin d)) {a : ℕ} (c₀ : Gam n d) (c : Fin a → Gam n d)
    (h₀ : c₀ ∈ (cone S : AddSubmonoid (Gam n d))) (hc : ∀ i, c i ∈ (cone S : AddSubmonoid (Gam n d)))
    (ht : 1 ≤ tdeg c₀ ∨ ∃ k, 1 ≤ tdeg (c k)) :
    form K (monL K c₀) (fun k => monL K (c k)) ∈ goodSpan K n d S a := by sorry
