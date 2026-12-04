-- Prove2me | Theorems.hex_d4.hex_3e.Thm_GlobalTheory_LieOfAdditive_existsUnique_lie_of_additive
-- name    : GlobalTheory.LieOfAdditive.existsUnique_lie_of_additive
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:30:35.106072+00:00
-- url     : https://prove2.me/theorems/d43eafec-626b-544b-8c7f-a126a87dd63d
-- title:
--   Lie Of Additive: exists Unique lie of additive
-- statement:
--   The Lie Of Additive construction uses the exists Unique lie of additive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueLieOfAdditive.lean#L10-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueLieOfAdditive.lean#L10-L43

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_81.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualOfCompatibleModPowStatement
import Definitions.hex_b7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDualTangentOfCoboundaryOneEqSmulStatement
import Definitions.hex_35.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLieOfAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.LieOfAdditive

theorem GlobalTheory.LieOfAdditive.existsUnique_lie_of_additive : ∀ (p : ℕ) (O : Type) [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O] (G : PDivGroup p O) (b : ∀ n, G.A n), (∀ n, ∃ z, cobOne O (G.A n) (b n) = (p : O) ^ n • z) → (∀ n, ∃ z, b (n + 1) = G.mulP n (b n) + (p : O) ^ n • z) → ∃! l : G.dual.Lie, ∀ (n : ℕ) (w : G.dual.omega) (φ : CartierDual O (G.A n)), dUnit O φ = w.1 n → (p : O) ^ n ∣ l w - φ (b n) := by sorry
