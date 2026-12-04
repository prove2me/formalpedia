-- Prove2me | Theorems.hex_b3.hex_d7.Thm_GlobalTheory_GKFactor_UnitaryInt_simpleU_pair_inversion
-- name    : GlobalTheory.GKFactor.UnitaryInt.simpleU_pair_inversion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:55:53.551512+00:00
-- url     : https://prove2.me/theorems/b3d739b4-1b33-51ff-9cf4-499ca473c054
-- title:
--   Unitary Int: simple U pair inversion
-- statement:
--   The Unitary Int construction uses the simple U pair inversion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMulSimpleUIntegral.lean#L129-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMulSimpleUIntegral.lean#L129-L135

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
variable {n : ℕ}

theorem GlobalTheory.GKFactor.UnitaryInt.simpleU_pair_inversion (k : Fin (n / 2)) (hk : k.val + 1 < n / 2) (a b : Fin n) (hab : a < b)
    (h : (simpleU k)⁻¹ b < (simpleU k)⁻¹ a) :
    (a.val = k.val ∧ b.val = k.val + 1) ∨ (a.val = n - 2 - k.val ∧ b.val = n - 1 - k.val) := by sorry
