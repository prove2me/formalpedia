-- Prove2me | Theorems.hex_c6.hex_4c.Thm_GlobalTheory_GKFactor_UnitaryInt_cell_conj_mul_integral
-- name    : GlobalTheory.GKFactor.UnitaryInt.cell_conj_mul_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:56:09.246774+00:00
-- url     : https://prove2.me/theorems/c64c4543-ced2-5eb6-b6b1-80c6d9228162
-- title:
--   Unitary Int: cell conj mul integral
-- statement:
--   The Unitary Int construction uses the cell conj mul integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMulSimpleUIntegral.lean#L43-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMulSimpleUIntegral.lean#L43-L123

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

theorem GlobalTheory.GKFactor.UnitaryInt.cell_conj_mul_integral (O : Subring L) {w' s : Equiv.Perm (Fin n)} {x' y : GL (Fin n) L}
    (hxO : x' ∈ GLint (Fin n) O) (hx : IsWeylRep w' x') (hy : IsWeylRep s y)
    (H1 : ∀ a b, a < b → s⁻¹ b < s⁻¹ a → w' a < w' b)
    (H2 : ∀ a b c, a < b → s⁻¹ b < s⁻¹ a → a < c → s⁻¹ c < s⁻¹ a → b < c → w' b < w' c)
    {u₁ u₂ : GL (Fin n) L} (hu₁ : u₁ ∈ cell x') (hu₂ : u₂ ∈ cell y)
    (hg : x' * u₂ * x'⁻¹ * u₁ ∈ GLint (Fin n) O) : u₁ ∈ GLint (Fin n) O ∧ u₂ ∈ GLint (Fin n) O := by sorry
