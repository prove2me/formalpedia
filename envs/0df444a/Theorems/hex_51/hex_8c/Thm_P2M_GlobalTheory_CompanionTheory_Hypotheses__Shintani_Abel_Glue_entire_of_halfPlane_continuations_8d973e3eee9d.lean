-- Prove2me | Theorems.hex_51.hex_8c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_Glue_entire_of_halfPlane_continuations_8d973e3eee9d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_Glue_entire_of_halfPlane_continuations_8d973e3eee9d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:07:24.998715+00:00
-- url     : https://prove2.me/theorems/518c3310-5080-53c4-a495-c799cfc10508
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Glue entire of half Plane continuations 8d973e3eee9d: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Glue entire of half Pl
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Glue entire of half Plane continuations 8d973e3eee9d construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Glue entire of half Plane continuations 8d973e3eee9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RealDifferenceConeBound.lean#L9-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RealDifferenceConeBound.lean#L9-L59

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_80.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RealDifferenceConeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.Glue

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_Glue_entire_of_halfPlane_continuations_8d973e3eee9d :
    ∀ (S : ℂ → ℂ) (G : ℕ → ℂ → ℂ), (∀ k, DifferentiableOn ℂ (G k) {s | -(k : ℝ) < s.re}) →
  (∀ k s, 1 < s.re → G k s = S s) → ∃ T : ℂ → ℂ, Differentiable ℂ T ∧ ∀ (k : ℕ) (s : ℂ), -(k : ℝ) < s.re → T s = G k s := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«Glue».«entire_of_halfPlane_continuations» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_Glue_entire_of_halfPlane_continuations_8d973e3eee9d
