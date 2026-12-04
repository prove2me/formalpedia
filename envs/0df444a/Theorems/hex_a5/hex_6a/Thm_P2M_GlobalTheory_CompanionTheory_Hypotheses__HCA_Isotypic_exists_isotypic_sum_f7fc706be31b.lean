-- Prove2me | Theorems.hex_a5.hex_6a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_exists_isotypic_sum_f7fc706be31b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_exists_isotypic_sum_f7fc706be31b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:04:57.233999+00:00
-- url     : https://prove2.me/theorems/a56adef8-0c1e-5c39-aec7-d4cb5fe1424c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic exists isotypic sum f7fc706be31b: P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic exists isotypic sum f7fc706be31b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic exists isotypic sum f7fc706be31b construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Isotypic exists isotypic sum f7fc706be31b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsIsotypicSum.lean#L117-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsIsotypicSum.lean#L117-L148

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_56.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsIsotypicSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Isotypic
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_exists_isotypic_sum_f7fc706be31b : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G) (hA : IsAdmOn G π) {v : H} (hv : IsKFinOn G π v), ∃ Y : Submodule ℂ H, FiniteDimensional ℂ Y ∧ v ∈ Y ∧ IsKStable G π Y ∧ ∀ D : Y →ₗ[ℂ] H, (∀ k ∈ maxCpt G, ∀ y y' : Y, (y' : H) = π k y → D y' = π k (D y)) → ∀ y, D y ∈ Y := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Isotypic».«exists_isotypic_sum» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Isotypic_exists_isotypic_sum_f7fc706be31b
