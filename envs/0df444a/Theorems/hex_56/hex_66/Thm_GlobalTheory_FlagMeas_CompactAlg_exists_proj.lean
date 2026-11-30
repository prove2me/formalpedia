-- Prove2me | Theorems.hex_56.hex_66.Thm_GlobalTheory_FlagMeas_CompactAlg_exists_proj
-- name    : GlobalTheory.FlagMeas.CompactAlg.exists_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:23:25.678992+00:00
-- url     : https://prove2.me/theorems/5666fad4-a8e6-5a2c-91d0-d1f91ad587a4
-- title:
--   Compact Alg: exists proj
-- statement:
--   The Compact Alg construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L98-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L98-L123

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_dd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInter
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
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.CompactAlg
variable {n : ℕ}

theorem GlobalTheory.FlagMeas.CompactAlg.exists_proj (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, Pᴴ = P ∧ (∀ y, P *ᵥ y ∈ W) ∧ (∀ y ∈ W, P *ᵥ y = y) ∧
      P.trace = Module.finrank ℂ W := by sorry
