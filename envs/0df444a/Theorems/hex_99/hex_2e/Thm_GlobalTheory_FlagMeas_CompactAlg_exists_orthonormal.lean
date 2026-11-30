-- Prove2me | Theorems.hex_99.hex_2e.Thm_GlobalTheory_FlagMeas_CompactAlg_exists_orthonormal
-- name    : GlobalTheory.FlagMeas.CompactAlg.exists_orthonormal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:27:37.998184+00:00
-- url     : https://prove2.me/theorems/992e1204-d5a6-4b97-9bc2-9f3864a34e60
-- title:
--   Compact Alg: exists orthonormal
-- statement:
--   The Compact Alg construction uses the exists orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L12-L40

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

theorem GlobalTheory.FlagMeas.CompactAlg.exists_orthonormal (S : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (d : ℕ) (hd : Module.finrank ℝ S = d) :
    ∃ E : Fin d → Matrix (Fin n) (Fin n) ℂ,
      (∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) ∧ Submodule.span ℝ (Set.range E) = S := by sorry
