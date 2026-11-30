-- Prove2me | Theorems.hex_bd.hex_89.Thm_GlobalTheory_T_exists_locallyConstant_kum_cup_coboundary_of_norm_surj
-- name    : GlobalTheory.T.exists_locallyConstant_kum_cup_coboundary_of_norm_surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:44:47.62917+00:00
-- url     : https://prove2.me/theorems/bd8953ad-f19f-5bcd-b88e-6e26145f57cc
-- title:
--   T: exists locally Constant kum cup coboundary of norm surj
-- statement:
--   The T construction uses the exists locally Constant kum cup coboundary of norm surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupKummerCoboundaryOfNormsStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupKummerCoboundaryOfNormsStatement.lean#L6-L11

import Mathlib
import Definitions.hex_56.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupKummerCoboundaryOfNorms
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_78.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupKummerCoboundaryOfNormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_locallyConstant_kum_cup_coboundary_of_norm_surj : ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (N : ℕ) (ζ : Ω), 0 < N →
  IsPrimitiveRoot ζ N → (∀ g : Ω ≃ₐ[K] Ω, g ζ = ζ) →
  (∀ (L : IntermediateField K Ω), FiniteDimensional K L → ∀ c : K, c ≠ 0 → ∃ x : L, Algebra.norm K x = c) →
  ∀ (a b : K) (α β : Ω), a ≠ 0 → b ≠ 0 → α ^ N = algebraMap K Ω a → β ^ N = algebraMap K Ω b →
  ∃ η : (Ω ≃ₐ[K] Ω) → ZMod N, IsLocallyConstant η ∧ ∀ g h, kum ζ α g * kum ζ β h = η h - η (g * h) + η g := by sorry
