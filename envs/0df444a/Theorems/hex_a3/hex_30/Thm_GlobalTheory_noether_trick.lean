-- Prove2me | Theorems.hex_a3.hex_30.Thm_GlobalTheory_noether_trick
-- name    : GlobalTheory.noether_trick
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:56.392696+00:00
-- url     : https://prove2.me/theorems/a3306c1d-42b1-4ad1-95fe-0c741dc7ba27
-- title:
--   Global Theory: noether trick
-- statement:
--   The Global Theory construction uses the noether trick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NoetherNormalizationFiniteAevalPowAdd.lean#L34-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NoetherNormalizationFiniteAevalPowAdd.lean#L34-L79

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

theorem GlobalTheory.noether_trick : ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (t a : A),
    (Polynomial.aeval (R := k) t).Finite → ∃ M : ℕ, (Polynomial.aeval (R := k) (t ^ M + a)).Finite := by sorry
