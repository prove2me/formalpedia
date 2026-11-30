-- Prove2me | Theorems.hex_b4.hex_74.Thm_GlobalTheory_AlgCutSubgroup_exists_subgroup
-- name    : GlobalTheory.AlgCutSubgroup.exists_subgroup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:13:50.974594+00:00
-- url     : https://prove2.me/theorems/b474fbf3-7b1f-531e-8f40-dffce2a2f5e3
-- title:
--   Alg Cut Subgroup: exists subgroup
-- statement:
--   The Alg Cut Subgroup construction uses the exists subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegralPointsAlgebraSubgroup.lean#L33-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIntegralPointsAlgebraSubgroup.lean#L33-L85

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_95.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalPointsCountableDiscreteSubgroupAdelic
import Definitions.hex_3f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralPointsAlgebraSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.AlgCutSubgroup
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.AlgCutSubgroup.exists_subgroup : ∀ (I : AutInst) (xf : I.Gf) (A : InfinitePlace I.F → Submodule ℂ (Matrix (Fin I.n) (Fin I.n) ℂ)), (∀ v, ∀ X ∈ A v, ∀ Y ∈ A v, X * Y ∈ A v) → (∀ v, ∀ X ∈ A v, Formalism.REAL.Jm (I.ε v) * Xᴴ * Formalism.REAL.Jm (I.ε v) ∈ A v) → ∃ Γ : Subgroup I.Ginf, (Γ : Set I.Ginf) = {g | g ∈ latGroup I xf ∧ ∀ v, uMat (g v) - 1 ∈ A v} := by sorry
