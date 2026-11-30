-- Prove2me | Theorems.hex_ce.hex_60.Thm_GlobalTheory_CasimirOrder_casimir_mul_pos
-- name    : GlobalTheory.CasimirOrder.casimir_mul_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:30:51.293801+00:00
-- url     : https://prove2.me/theorems/ce60be45-0f67-5ebe-8f83-40eb7f69c1da
-- title:
--   Casimir Order: casimir mul pos
-- statement:
--   The Casimir Order construction uses the casimir mul pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCasimirElementMulPos.lean#L9-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCasimirElementMulPos.lean#L9-L59

import Mathlib
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjugateGramSymm
import Definitions.hex_4b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCasimirElementMulPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CasimirOrder
open GlobalTheory GlobalTheory.CasimirOrder
open Matrix

theorem GlobalTheory.CasimirOrder.casimir_mul_pos {O : Type} [Ring O] {r : ℕ} (x : Module.Basis (Fin r) ℤ O) (s : O →+ O)
    (φ : O →+ ℤ) (hs : ∀ a b, s (a * b) = s b * s a) (hss : ∀ a, s (s a) = a)
    (_hφc : ∀ a b, φ (a * b) = φ (b * a)) (hφs : ∀ a, φ (s a) = φ a)
    (hp : ∀ a, a ≠ 0 → 0 < φ (s a * a)) :
    ∀ u, u ≠ 0 → 0 < φ (s (casimir (⇑x) s φ * u) * u) := by sorry
