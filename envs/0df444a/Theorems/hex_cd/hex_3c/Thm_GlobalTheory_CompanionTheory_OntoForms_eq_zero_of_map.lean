-- Prove2me | Theorems.hex_cd.hex_3c.Thm_GlobalTheory_CompanionTheory_OntoForms_eq_zero_of_map
-- name    : GlobalTheory.CompanionTheory.OntoForms.eq_zero_of_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:44:21.364955+00:00
-- url     : https://prove2.me/theorems/cd3c7496-7652-59cb-8946-5852e04eb694
-- title:
--   Onto Forms: eq zero of map
-- statement:
--   The Onto Forms construction uses the eq zero of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L92-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L92-L151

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

theorem GlobalTheory.CompanionTheory.OntoForms.eq_zero_of_map {A B M N Q : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (hs : Function.Surjective (algebraMap A B)) [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] [Module B N] [IsScalarTower A B N] [AddCommGroup Q] [Module A Q] [Module B Q]
    [IsScalarTower A B Q] (f : M →ₗ[A] N) (hf : Function.Surjective f) (a : ℕ)
    (p : ⋀[A]^a M →ₗ[A] Q)
    (hp : ∀ (v : Fin a → M) k, f (v k) = 0 → p (ιMulti A a v) = 0)
    (T : ⋀[A]^a M →ₗ[A] ⋀[B]^a N)
    (hT : ∀ v, T (ιMulti A a v) = ιMulti B a fun k => f (v k))
    (ω : ⋀[A]^a M) (h0 : T ω = 0) : p ω = 0 := by sorry
