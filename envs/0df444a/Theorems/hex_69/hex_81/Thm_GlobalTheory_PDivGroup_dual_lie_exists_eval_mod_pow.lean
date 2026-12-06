-- Prove2me | Theorems.hex_69.hex_81.Thm_GlobalTheory_PDivGroup_dual_lie_exists_eval_mod_pow
-- name    : GlobalTheory.PDivGroup.dual_lie_exists_eval_mod_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:46:59.072794+00:00
-- url     : https://prove2.me/theorems/698103ac-be8b-51d6-b975-0903dfb9d229
-- title:
--   PDiv Group: dual lie exists eval mod pow
-- statement:
--   The PDiv Group construction uses the dual lie exists eval mod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLieExistsAdditiveEvalModPrimePow.lean#L13-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLieExistsAdditiveEvalModPrimePow.lean#L13-L43

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_93.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualTangentModEqEvalAdditiveStatement
import Definitions.hex_3b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLieExistsAdditiveEvalModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory

theorem GlobalTheory.PDivGroup.dual_lie_exists_eval_mod_pow : ∀ (p : ℕ) (O : Type) [CommRing O]
    (G : PDivGroup p O) (l : G.dual.Lie) (n : ℕ), ∃ (b : G.A n) (z : G.A n ⊗[O] G.A n),
    cobOne O (G.A n) b = (p : O) ^ n • z ∧ ∀ (w : G.dual.omega) (φ : CartierDual O (G.A n)),
    dUnit O φ = w.1 n → (p : O) ^ n ∣ l w - φ b := by sorry
