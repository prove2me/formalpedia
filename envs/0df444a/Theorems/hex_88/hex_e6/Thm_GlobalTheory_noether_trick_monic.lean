-- Prove2me | Theorems.hex_88.hex_e6.Thm_GlobalTheory_noether_trick_monic
-- name    : GlobalTheory.noether_trick_monic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:34:00.185541+00:00
-- url     : https://prove2.me/theorems/88e60d4b-04db-4f65-96b5-d51eff80cd81
-- title:
--   Global Theory: noether trick monic
-- statement:
--   The Global Theory construction uses the noether trick monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NoetherNormalizationFiniteAevalPowAdd.lean#L6-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NoetherNormalizationFiniteAevalPowAdd.lean#L6-L32

import Mathlib
import Definitions.hex_91.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoetherNormalizationFiniteAevalPowAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.noether_trick_monic {k : Type} [Field k] (f : Polynomial (Polynomial k)) (hf : f.Monic)
    (M : ℕ) (hM0 : M ≠ 0) (hM : ∀ i, (f.coeff i).natDegree < M) :
    (f.eval₂ (Polynomial.mapRingHom (Polynomial.C : k →+* Polynomial k))
      ((Polynomial.X : Polynomial (Polynomial k)) ^ M - Polynomial.C Polynomial.X)).Monic := by sorry
