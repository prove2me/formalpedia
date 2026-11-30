-- Prove2me | Theorems.hex_b1.hex_4e.Thm_GlobalTheory_T_unitriangular_induction_on_transvections
-- name    : GlobalTheory.T.unitriangular_induction_on_transvections
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:22:53.832176+00:00
-- url     : https://prove2.me/theorems/b14ea76a-8858-4288-8bff-a4ef06694b7f
-- title:
--   T: unitriangular induction on transvections
-- statement:
--   The T construction uses the unitriangular induction on transvections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitriangularInductionTransvectionStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitriangularInductionTransvectionStatement.lean#L5-L6

import Mathlib
import Definitions.hex_3f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitriangularInductionTransvection
import Definitions.hex_e3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitriangularInductionTransvectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitriangular_induction_on_transvections : ∀ (n : ℕ) (P : GL (Fin n) ℂ → Prop), P 1 → (∀ A B, P A → P B → P (A * B)) → (∀ (i j : Fin n), i < j → ∀ (s : ℂ) (B : GL (Fin n) ℂ), B.val = transvection i j s → P B) → ∀ U : GL (Fin n) ℂ, U.val.BlockTriangular id → (∀ i, U.val i i = 1) → P U := by sorry
