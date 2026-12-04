-- Prove2me | Theorems.hex_d0.hex_2d.Thm_GlobalTheory_GKFactor_UnitaryInt_mem_GLint_iff_entries
-- name    : GlobalTheory.GKFactor.UnitaryInt.mem_GLint_iff_entries
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:17:54.355796+00:00
-- url     : https://prove2.me/theorems/d02df9c9-59f1-5063-97d4-6e1e3af1b19e
-- title:
--   Unitary Int: mem GLint iff entries
-- statement:
--   The Unitary Int construction uses the mem GLint iff entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMulSimpleUIntegral.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellMulSimpleUIntegral.lean#L14-L26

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

theorem GlobalTheory.GKFactor.UnitaryInt.mem_GLint_iff_entries (O : Subring L) (g : GL (Fin n) L) :
    g ∈ GLint (Fin n) O ↔ (∀ i j, (M g) i j ∈ O) ∧ ∀ i j, (M g⁻¹) i j ∈ O := by sorry
