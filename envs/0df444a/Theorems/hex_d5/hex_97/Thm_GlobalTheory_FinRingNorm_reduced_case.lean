-- Prove2me | Theorems.hex_d5.hex_97.Thm_GlobalTheory_FinRingNorm_reduced_case
-- name    : GlobalTheory.FinRingNorm.reduced_case
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:13.908572+00:00
-- url     : https://prove2.me/theorems/d597e8d1-fd5f-51f3-b973-5c97f3c2468b
-- title:
--   Fin Ring Norm: reduced case
-- statement:
--   The Fin Ring Norm construction uses the reduced case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRingNormFormSurjective.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRingNormFormSurjective.lean#L22-L40

import Mathlib
import Definitions.hex_61.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntRing
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingNormFormSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain GlobalTheory.TauNorm Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.FinRingNorm

theorem GlobalTheory.FinRingNorm.reduced_case (S : Type) [CommRing S] [Finite S] [IsReduced S] (h2 : IsUnit (2 : S))
    (d s : S) (hd : IsUnit d) : ∃ a b : S, a ^ 2 - d * b ^ 2 = s := by sorry
