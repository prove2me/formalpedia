-- Prove2me | Theorems.hex_cf.hex_e6.Thm_GlobalTheory_LocMatrix_locOrder_eq_of_le
-- name    : GlobalTheory.LocMatrix.locOrder_eq_of_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:58:37.561756+00:00
-- url     : https://prove2.me/theorems/cfe64fee-3424-5d2f-9cea-83611ba29d26
-- title:
--   Loc Matrix: loc Order eq of le
-- statement:
--   The Loc Matrix construction uses the loc Order eq of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinLocalOrderTensorPadicMatrixAlmostAll.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinLocalOrderTensorPadicMatrixAlmostAll.lean#L18-L25

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_72.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsScalarTowerCenAlgebra
import Definitions.hex_7a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionAvoidPrime
import Definitions.hex_08.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenOrderFinite
import Definitions.hex_0b.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderContainingIntegers
import Definitions.hex_be.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicFreeAlmostAllStatement
import Definitions.hex_7b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicIsAzumayaAlmostAllStatement
import Definitions.hex_e4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaFreeRankSqEquivMatrixOverLocalStatement
import Definitions.hex_5c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaMatrixOfFinitePadicAlgebraOfLocalStatement
import Definitions.hex_7f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinLocalOrderTensorPadicMatrixAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.LKInvGood
open GlobalTheory GlobalTheory.LocMatrix

theorem GlobalTheory.LocMatrix.locOrder_eq_of_le {B : Type} [Ring B] [Algebra ℚ B] (OB Λ : Subring B) (hle : OB ≤ Λ)
    (N : ℕ) (hN : 0 < N) (hNΛ : ∀ x ∈ Λ, (N : B) * x ∈ OB) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ N) :
    locOrder ℓ OB = locOrder ℓ Λ := by sorry
