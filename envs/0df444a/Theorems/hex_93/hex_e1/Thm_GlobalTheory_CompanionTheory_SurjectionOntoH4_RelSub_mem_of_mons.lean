-- Prove2me | Theorems.hex_93.hex_e1.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_mem_of_mons
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.mem_of_mons
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:52.404402+00:00
-- url     : https://prove2.me/theorems/93e1180b-e428-5ee9-9f0a-e9790af70fe2
-- title:
--   Rel Sub: mem of mons
-- statement:
--   The Rel Sub construction uses the mem of mons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L215-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L215-L226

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

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.mem_of_mons (S : Finset (Fin d)) {a : ℕ} (q₀ : Prop) (q : Fin a → Prop) (hq : q₀ ∨ ∃ k, q k)
    (y₀ : R0 K n d S) (h₀ : y₀ ∈ MonS K n S q₀) (y : Fin a → R0 K n d S) (hy : ∀ i, y i ∈ MonS K n S (q i)) :
    omMap (incl le_top) a (form K y₀ y) ∈ goodSpan K n d S a := by sorry
