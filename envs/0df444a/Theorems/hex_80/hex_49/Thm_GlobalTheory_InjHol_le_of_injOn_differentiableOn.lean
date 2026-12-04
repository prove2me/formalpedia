-- Prove2me | Theorems.hex_80.hex_49.Thm_GlobalTheory_InjHol_le_of_injOn_differentiableOn
-- name    : GlobalTheory.InjHol.le_of_injOn_differentiableOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:22:39.020065+00:00
-- url     : https://prove2.me/theorems/8049b8b2-02b7-52a5-ba7f-d62c33ba4512
-- title:
--   Inj Hol: le of inj On differentiable On
-- statement:
--   The Inj Hol construction uses the le of inj On differentiable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfInjOnDifferentiableOnComplex.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfInjOnDifferentiableOnComplex.lean#L22-L43

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_79.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotInjOnOfFderivEqZero
import Definitions.hex_bf.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfInjOnDifferentiableOnComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open GlobalTheory GlobalTheory.InjHol

theorem GlobalTheory.InjHol.le_of_injOn_differentiableOn :
    ∀ (d d' : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → (Fin d' → ℂ)), IsOpen U →
      U.Nonempty → DifferentiableOn ℂ f U → Set.InjOn f U → d ≤ d' := by sorry
