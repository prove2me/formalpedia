-- Prove2me | Theorems.hex_5a.hex_16.Thm_GlobalTheory_K5_Dense_exists_of_seq
-- name    : GlobalTheory.K5.Dense.exists_of_seq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:45:23.74693+00:00
-- url     : https://prove2.me/theorems/5a160dc5-f8c3-4cc2-91af-dcce015e1191
-- title:
--   Dense: exists of seq
-- statement:
--   The Dense construction uses the exists of seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeometricGaloisDenseTauPowMulFixingQRoots.lean#L24-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeometricGaloisDenseTauPowMulFixingQRoots.lean#L24-L65

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_e2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisDenseTauPowMulFixingQRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Dense
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.Dense.exists_of_seq (h : IsClo p Ω) (P : ℕ → Ω → Set Ω)
    (hP : ∀ n, ∃ σ : Gal p Ω, ∀ m ≤ n, ∀ x, σ x ∈ P m x) :
    ∃ σ : Gal p Ω, ∀ n x, σ x ∈ P n x := by sorry
