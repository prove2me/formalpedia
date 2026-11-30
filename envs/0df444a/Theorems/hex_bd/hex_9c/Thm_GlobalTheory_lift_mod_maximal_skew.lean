-- Prove2me | Theorems.hex_bd.hex_9c.Thm_GlobalTheory_lift_mod_maximal_skew
-- name    : GlobalTheory.lift_mod_maximal_skew
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T23:07:14.440939+00:00
-- url     : https://prove2.me/theorems/bd9c62b7-fc20-468c-853e-dbc4d800757e
-- title:
--   Global Theory: lift mod maximal skew
-- statement:
--   The Global Theory construction uses the lift mod maximal skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftModMaximalSkew.lean#L6-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftModMaximalSkew.lean#L6-L52

import Mathlib
import Definitions.hex_63.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftModMaximalSkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.lift_mod_maximal_skew : ∀ (O : Type) [CommRing O] [IsLocalRing O] (c : O →+* O), (∀ x, c (c x) = x) → IsUnit (2 : O) →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) O), (∀ i j, c (J j i) = J i j) → IsUnit J.det →
    ∀ Z₀ : Matrix (Fin n) (Fin n) O, (∀ i j, (Z₀ᵀ * J + J * Z₀.map c) i j ∈ IsLocalRing.maximalIdeal O) →
      ∃ Z : Matrix (Fin n) (Fin n) O, Zᵀ * J + J * Z.map c = 0 ∧ ∀ i j, Z i j - Z₀ i j ∈ IsLocalRing.maximalIdeal O := by sorry
