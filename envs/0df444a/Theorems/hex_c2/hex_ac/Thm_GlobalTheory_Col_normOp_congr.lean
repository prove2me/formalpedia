-- Prove2me | Theorems.hex_c2.hex_ac.Thm_GlobalTheory_Col_normOp_congr
-- name    : GlobalTheory.Col.normOp_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:00:27.000996+00:00
-- url     : https://prove2.me/theorems/c2ace0ac-02c4-457c-b7b0-64ab5af038af
-- title:
--   Col: norm Op congr
-- statement:
--   The Col construction uses the norm Op congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormOpCongr.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormOpCongr.lean#L10-L15

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_98.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOneAddXPow
import Definitions.hex_ec.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpCongrOfBasis
import Definitions.hex_d5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.Col

theorem GlobalTheory.Col.normOp_congr : ∀ (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (σ : R ≃+* R), FrobLift R p σ →
    ∀ (h₁ h₂ r : PowerSeries R) (k : ℕ), 1 ≤ k → IsUnit h₂ → h₁ = h₂ + (p : PowerSeries R) ^ k * r →
    ∃ r' : PowerSeries R, normOp p h₁ = normOp p h₂ + (p : PowerSeries R) ^ (k + 1) * r' := by sorry
