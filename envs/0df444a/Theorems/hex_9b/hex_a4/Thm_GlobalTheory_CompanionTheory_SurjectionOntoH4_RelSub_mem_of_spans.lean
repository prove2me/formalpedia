-- Prove2me | Theorems.hex_9b.hex_a4.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_mem_of_spans
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.mem_of_spans
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:54.607323+00:00
-- url     : https://prove2.me/theorems/9ba43882-2fa7-5101-8f77-a66cb77f161c
-- title:
--   Rel Sub: mem of spans
-- statement:
--   The Rel Sub construction uses the mem of spans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L274-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L274-L292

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

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.mem_of_spans (S : Finset (Fin d)) {a : ℕ} (q₀ : Prop) (q : Fin a → Prop) (hq : q₀ ∨ ∃ k, q k)
    (y₀ : R0 K n d S) (h₀ : y₀ ∈ Submodule.span K (MonS K n S q₀)) (y : Fin a → R0 K n d S)
    (hy : ∀ i, y i ∈ Submodule.span K (MonS K n S (q i))) :
    omMap (incl le_top) a (form K y₀ y) ∈ goodSpan K n d S a := by sorry
