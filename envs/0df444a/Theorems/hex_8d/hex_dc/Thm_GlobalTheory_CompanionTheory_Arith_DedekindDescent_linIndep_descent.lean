-- Prove2me | Theorems.hex_8d.hex_dc.Thm_GlobalTheory_CompanionTheory_Arith_DedekindDescent_linIndep_descent
-- name    : GlobalTheory.CompanionTheory.Arith.DedekindDescent.linIndep_descent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:51:33.090309+00:00
-- url     : https://prove2.me/theorems/8ddcf173-cfd8-4ca2-9aba-32876336a870
-- title:
--   Dedekind Descent: lin Indep descent
-- statement:
--   The Dedekind Descent construction uses the lin Indep descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LinIndepDescent.lean#L37-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LinIndepDescent.lean#L37-L81

import Mathlib
import Definitions.hex_c2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LinIndepDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Arith GlobalTheory.CompanionTheory.Arith.DedekindDescent

theorem GlobalTheory.CompanionTheory.Arith.DedekindDescent.linIndep_descent : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (J : Type) (K : J → Type) [∀ j, Field (K j)] [∀ j, Algebra F (K j)] [∀ j, FiniteDimensional F (K j)] (ι : Type) [Fintype ι] (v : ι → ∀ j, K j), (∀ a : ι → F, (∀ j, ∑ l, algebraMap F (K j) (a l) * v l j = 0) → a = 0) → ∀ d : ι → ℂ, (∀ j (τ : K j →+* ℂ), τ.comp (algebraMap F (K j)) = σ → ∑ l, d l * τ (v l j) = 0) → d = 0 := by sorry
