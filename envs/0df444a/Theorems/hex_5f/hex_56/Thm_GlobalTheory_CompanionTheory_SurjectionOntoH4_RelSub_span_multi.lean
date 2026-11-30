-- Prove2me | Theorems.hex_5f.hex_56.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_span_multi
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.span_multi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:43.092229+00:00
-- url     : https://prove2.me/theorems/5f56f7df-69b8-5126-b878-31cb83febda0
-- title:
--   Rel Sub: span multi
-- statement:
--   The Rel Sub construction uses the span multi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L13-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L13-L50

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

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.span_multi {K M N ι : Type} [Semiring K] [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    [Fintype ι] [DecidableEq ι] (F : (ι → M) → N) (T : Submodule K N)
    (hadd : ∀ (x : ι → M) (i : ι) (y z : M), F (Function.update x i (y + z)) =
      F (Function.update x i y) + F (Function.update x i z))
    (hsmul : ∀ (x : ι → M) (i : ι) (c : K) (y : M), F (Function.update x i (c • y)) =
      c • F (Function.update x i y))
    (V : ι → Set M) (h : ∀ x : ι → M, (∀ i, x i ∈ V i) → F x ∈ T)
    (x : ι → M) (hx : ∀ i, x i ∈ Submodule.span K (V i)) : F x ∈ T := by sorry
