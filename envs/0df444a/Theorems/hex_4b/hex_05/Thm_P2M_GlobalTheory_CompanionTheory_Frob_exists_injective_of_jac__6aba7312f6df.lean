-- Prove2me | Theorems.hex_4b.hex_05.Thm_P2M_GlobalTheory_CompanionTheory_Frob_exists_injective_of_jac__6aba7312f6df
-- name    : P2M_GlobalTheory_CompanionTheory_Frob_exists_injective_of_jac__6aba7312f6df
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:01:25.657281+00:00
-- url     : https://prove2.me/theorems/4b05ca18-f9ad-5b9c-8eea-ac8711dc262a
-- title:
--   P2 M Global Theory Companion Theory Frob exists injective of jac  6aba7312f6df: P2 M Global Theory Companion Theory Frob exists injective of jac  6aba7312f6df
-- statement:
--   The P2 M Global Theory Companion Theory Frob exists injective of jac  6aba7312f6df construction uses the P2 M Global Theory Companion Theory Frob exists injective of jac  6aba7312f6df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalMapLaw.lean#L87-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalMapLaw.lean#L87-L101

import Mathlib
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_48.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMapLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Frob
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b : ℕ} {V W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

theorem P2M_GlobalTheory_CompanionTheory_Frob_exists_injective_of_jac__6aba7312f6df : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (a b : ℕ) (V W W' : Type) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (π : Representation ℂ (GL (Fin (a + b)) k) V) (σ : Representation ℂ (GL (Fin a) k) W)
    (ρ : Representation ℂ (GL (Fin b) k) W'), IsSmooth π → π.IsIrreducible →
    ∀ φ : (jac₂ (stdSum (rfl : a + b = a + b)) π).IntertwiningMap (extTensor σ ρ), φ ≠ 0 →
      ∃ ψ : π.IntertwiningMap (prod₂ σ ρ), Function.Injective ψ := by sorry

alias «GlobalTheory».«CompanionTheory».«Frob».«exists_injective_of_jac₂» := P2M_GlobalTheory_CompanionTheory_Frob_exists_injective_of_jac__6aba7312f6df
