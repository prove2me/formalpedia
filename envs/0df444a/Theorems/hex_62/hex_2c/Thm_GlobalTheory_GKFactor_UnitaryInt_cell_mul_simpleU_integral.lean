-- Prove2me | Theorems.hex_62.hex_2c.Thm_GlobalTheory_GKFactor_UnitaryInt_cell_mul_simpleU_integral
-- name    : GlobalTheory.GKFactor.UnitaryInt.cell_mul_simpleU_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:05:05.243515+00:00
-- url     : https://prove2.me/theorems/622c78a4-fa9b-5c6b-8766-f93ee4ac0868
-- title:
--   Unitary Int: cell mul simple U integral
-- statement:
--   The Unitary Int construction uses the cell mul simple U integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMulSimpleUIntegral.lean#L205-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMulSimpleUIntegral.lean#L205-L213

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_e7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylRepInvMulDiag
import Definitions.hex_b8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellMulSimpleUIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.WeylCell Formalism.UG
open GlobalTheory GlobalTheory.GKFactor GlobalTheory.GKFactor.UnitaryInt
open GlobalTheory.GKFactor
variable {L : Type} [Field L] {n : ℕ}
local notation "M" x:max => ((x : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)

theorem GlobalTheory.GKFactor.UnitaryInt.cell_mul_simpleU_integral : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (n : ℕ)
    (w' : Equiv.Perm (Fin n)) (k : Fin (n / 2)),
    (∀ i : Fin n, w' i.rev = (w' i).rev) → w' (lo k) < w' (partnerU k) → ∀ (x' y : GL (Fin n) L),
    x' ∈ GLint (Fin n) (intL L) → IsWeylRep w' x' → IsWeylRep (simpleU k) y →
    ∀ u₁ ∈ cell x', ∀ u₂ ∈ cell y, x' * u₂ * x'⁻¹ * u₁ ∈ GLint (Fin n) (intL L) →
      u₁ ∈ GLint (Fin n) (intL L) ∧ u₂ ∈ GLint (Fin n) (intL L) := by sorry
