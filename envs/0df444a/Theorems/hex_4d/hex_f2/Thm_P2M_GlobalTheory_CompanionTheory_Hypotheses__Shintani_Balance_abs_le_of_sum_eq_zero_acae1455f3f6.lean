-- Prove2me | Theorems.hex_4d.hex_f2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Balance_abs_le_of_sum_eq_zero_acae1455f3f6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Balance_abs_le_of_sum_eq_zero_acae1455f3f6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:07:53.822291+00:00
-- url     : https://prove2.me/theorems/4df297ec-4ba0-56c2-8bc9-ddaa54522348
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Balance abs le of sum eq zero acae1455f3f6: P2 M Global Theory Companion Theory Hypotheses  Shintani Balance abs le of sum eq zero acae1455f3f6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Balance abs le of sum eq zero acae1455f3f6 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Balance abs le of sum eq zero acae1455f3f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PlaceApply.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PlaceApply.lean#L16-L38

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_db.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitPowerInCongruenceStatement
import Definitions.hex_8f.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitLogLatticeBoundedTranslateStatement
import Definitions.hex_a0.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PlaceApply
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Balance

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Balance_abs_le_of_sum_eq_zero_acae1455f3f6 {F : Type} [Field F] [NumberField F] (f : InfinitePlace F → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hs : ∑ w, f w = 0) (hf : ∀ w, w ≠ w₀ → |f w| ≤ C) (w : InfinitePlace F) :
    |f w| ≤ (Fintype.card (InfinitePlace F) : ℝ) * C := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Balance».«abs_le_of_sum_eq_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Balance_abs_le_of_sum_eq_zero_acae1455f3f6
