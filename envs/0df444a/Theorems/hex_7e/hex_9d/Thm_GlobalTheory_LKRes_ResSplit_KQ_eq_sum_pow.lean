-- Prove2me | Theorems.hex_7e.hex_9d.Thm_GlobalTheory_LKRes_ResSplit_KQ_eq_sum_pow
-- name    : GlobalTheory.LKRes.ResSplit.KQ_eq_sum_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:48:37.163487+00:00
-- url     : https://prove2.me/theorems/7e9d2c1a-f6eb-5de9-b347-621ef5fba47b
-- title:
--   Res Split: KQ eq sum pow
-- statement:
--   The Res Split construction uses the KQ eq sum pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedExtensionBasis.lean#L54-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedExtensionBasis.lean#L54-L87

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_78.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit

theorem GlobalTheory.LKRes.ResSplit.KQ_eq_sum_pow : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ), 0 < r →
    ∀ (ζ : Qr p r), IsPrimitiveRoot (ζ : PadicAlgCl p) (p ^ r - 1) →
    ∀ x : KQ p K r, ∃ c : Fin r → K, x = ∑ j : Fin r, inclK p K r (c j) * inclQ p K r ζ ^ (j : ℕ) := by sorry
