-- Prove2me | Theorems.hex_a4.hex_71.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_bounded_ratio_on_basis_cone_8eb22e73bfeb
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_bounded_ratio_on_basis_cone_8eb22e73bfeb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:08:50.464137+00:00
-- url     : https://prove2.me/theorems/a47167e2-a248-5d1d-bab5-b2bdbb1c01d7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones bounded ratio on basis cone 8eb22e73bfeb: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones bounded ratio on basis cone 8eb2
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones bounded ratio on basis cone 8eb22e73bfeb construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones bounded ratio on basis cone 8eb22e73bfeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TotallyPositiveBasisRatioBound.lean#L21-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TotallyPositiveBasisRatioBound.lean#L21-L55

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_13.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyPositiveBasisRatioBound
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
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_bounded_ratio_on_basis_cone_8eb22e73bfeb : ∀ (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ F), (∀ i, TotPos F (b i)) →
    ∃ R : ℝ, 0 < R ∧ ∀ x : F, (∀ i, 0 < b.repr x i) → ∀ σ τ : F →+* ℝ, σ x ≤ R * τ x := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«bounded_ratio_on_basis_cone» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_bounded_ratio_on_basis_cone_8eb22e73bfeb
