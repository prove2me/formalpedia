-- Prove2me | Theorems.hex_5f.hex_e5.Thm_GlobalTheory_RadicalAlg_mem_fullLowering
-- name    : GlobalTheory.RadicalAlg.mem_fullLowering
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:26:36.694168+00:00
-- url     : https://prove2.me/theorems/5fe54b51-9026-5f1f-9334-cef35bb18a31
-- title:
--   Radical Alg: mem full Lowering
-- statement:
--   The Radical Alg construction uses the mem full Lowering property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L298-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L298-L302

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

theorem GlobalTheory.RadicalAlg.mem_fullLowering {X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)} : X ∈ fullLowering ε W ↔
    X ∈ lowering ε W ∧ ∀ i : Fin a, X ∈ mapsInto (perp ε (W i.castSucc)) (perp ε (W i.succ)) := by sorry
