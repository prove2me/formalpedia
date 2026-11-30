-- Prove2me | Theorems.hex_5d.hex_3a.Thm_GlobalTheory_CompanionTheory_OntoForms_mem_of_map_eq_zero
-- name    : GlobalTheory.CompanionTheory.OntoForms.mem_of_map_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:26.719557+00:00
-- url     : https://prove2.me/theorems/5d3a0a07-dcb5-58cf-8bdd-8304557df3ea
-- title:
--   Onto Forms: mem of map eq zero
-- statement:
--   The Onto Forms construction uses the mem of map eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L183-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L183-L203

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower

theorem GlobalTheory.CompanionTheory.OntoForms.mem_of_map_eq_zero {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (hs : Function.Surjective (algebraMap A B)) [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] [Module B N] [IsScalarTower A B N] (f : M →ₗ[A] N)
    (hf : Function.Surjective f) (a : ℕ) (P : Submodule A (⋀[A]^a M))
    (hP : ∀ (v : Fin a → M) k, f (v k) = 0 → ιMulti A a v ∈ P)
    (hI : ∀ c : A, algebraMap A B c = 0 → ∀ ω : ⋀[A]^a M, c • ω ∈ P)
    (T : ⋀[A]^a M →ₗ[A] ⋀[B]^a N)
    (hT : ∀ v, T (ιMulti A a v) = ιMulti B a fun k => f (v k))
    (ω : ⋀[A]^a M) (h0 : T ω = 0) : ω ∈ P := by sorry
