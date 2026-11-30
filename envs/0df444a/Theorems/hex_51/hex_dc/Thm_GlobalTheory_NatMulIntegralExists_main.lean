-- Prove2me | Theorems.hex_51.hex_dc.Thm_GlobalTheory_NatMulIntegralExists_main
-- name    : GlobalTheory.NatMulIntegralExists.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:05:22.661797+00:00
-- url     : https://prove2.me/theorems/51dc1792-5082-57d0-b131-0734db4eee85
-- title:
--   Nat Mul Integral Exists: main
-- statement:
--   The Nat Mul Integral Exists construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNatMulIntegral.lean#L23-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNatMulIntegral.lean#L23-L57

import Mathlib
import Definitions.hex_70.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NatMulIntegralExists
open NumberField

theorem GlobalTheory.NatMulIntegralExists.main : ∀ {E : Type} [inst : Field E] [NumberField E] {r : ℕ}
    (Λ : Submodule (NumberField.RingOfIntegers E) (Fin r → E)),
    Submodule.span E (↑Λ : Set (Fin r → E)) = ⊤ →
    ∀ (w : Fin r → E), ∃ (k : ℕ), (0 : ℕ) < k ∧ (↑k : E) • w ∈ Λ := by sorry
