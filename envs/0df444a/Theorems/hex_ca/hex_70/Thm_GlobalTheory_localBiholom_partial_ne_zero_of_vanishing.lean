-- Prove2me | Theorems.hex_ca.hex_70.Thm_GlobalTheory_localBiholom_partial_ne_zero_of_vanishing
-- name    : GlobalTheory.localBiholom_partial_ne_zero_of_vanishing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:07.620544+00:00
-- url     : https://prove2.me/theorems/ca701827-a5ac-5b58-802d-89c4d03dee36
-- title:
--   Global Theory: local Biholom partial ne zero of vanishing
-- statement:
--   The Global Theory construction uses the local Biholom partial ne zero of vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseMapCoordDerivativeNeZero.lean#L8-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseMapCoordDerivativeNeZero.lean#L8-L72

import Mathlib
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseMapCoordDerivativeNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
open GlobalTheory

theorem GlobalTheory.localBiholom_partial_ne_zero_of_vanishing :
    ∀ {e : ℕ} (T S : (Fin e → ℂ) → (Fin e → ℂ)) (z0 : Fin e → ℂ) (j k : Fin e),
      DifferentiableAt ℂ T z0 → DifferentiableAt ℂ S (T z0) → S (T z0) = z0 →
      (∀ᶠ w in 𝓝 (T z0), T (S w) = w) → z0 k = 0 →
      (∀ᶠ z in 𝓝 z0, z k = 0 → T z j = 0) →
      fderiv ℂ (fun z => T z j) z0 (Pi.single k 1) ≠ 0 := by sorry
