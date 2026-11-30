-- Prove2me | Theorems.hex_91.hex_a1.Thm_GlobalTheory_RadicalAlg_finrank_fixed
-- name    : GlobalTheory.RadicalAlg.finrank_fixed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:18:21.431052+00:00
-- url     : https://prove2.me/theorems/91a131f2-fbc2-40ad-97b2-5fb49aeafc61
-- title:
--   Radical Alg: finrank fixed
-- statement:
--   The Radical Alg construction uses the finrank fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L149-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L149-L197

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg

theorem GlobalTheory.RadicalAlg.finrank_fixed {M : Type} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
    [FiniteDimensional ℂ M]
    (σ : M →+ M) (hσ : ∀ x, σ (σ x) = x) (hc : ∀ (c : ℂ) x, σ (c • x) = star c • σ x)
    (S : Submodule ℂ M) (hS : ∀ x ∈ S, σ x ∈ S) (P : Submodule ℝ M)
    (hP : ∀ x, x ∈ P ↔ x ∈ S ∧ σ x = x) : Module.finrank ℝ P = Module.finrank ℂ S := by sorry
