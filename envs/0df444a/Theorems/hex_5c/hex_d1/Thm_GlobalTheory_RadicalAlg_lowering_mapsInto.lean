-- Prove2me | Theorems.hex_5c.hex_d1.Thm_GlobalTheory_RadicalAlg_lowering_mapsInto
-- name    : GlobalTheory.RadicalAlg.lowering_mapsInto
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:16:48.791066+00:00
-- url     : https://prove2.me/theorems/5cd1ce08-4eb6-57dc-bcbc-5827ed7eabeb
-- title:
--   Radical Alg: lowering maps Into
-- statement:
--   The Radical Alg construction uses the lowering maps Into property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L314-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L314-L323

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
open Formalism.REAL
variable {n : ℕ} (ε : Fin n → Bool)
variable {a : ℕ} (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ))
variable {ε W} {j : Fin a → ℕ}

theorem GlobalTheory.RadicalAlg.lowering_mapsInto (h : IsIsoFlag ε j W) {X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    (hX : ∀ i : Fin a, X ∈ mapsInto (W i.succ) (W i.castSucc)) (k : Fin (a + 1)) :
    X ∈ mapsInto (W k) (W k) := by sorry
