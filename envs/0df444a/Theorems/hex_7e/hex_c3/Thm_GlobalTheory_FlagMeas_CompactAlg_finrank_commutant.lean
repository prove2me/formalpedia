-- Prove2me | Theorems.hex_7e.hex_c3.Thm_GlobalTheory_FlagMeas_CompactAlg_finrank_commutant
-- name    : GlobalTheory.FlagMeas.CompactAlg.finrank_commutant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:24:29.114353+00:00
-- url     : https://prove2.me/theorems/7ec36a0f-ee70-5993-a219-d2e783aeeb43
-- title:
--   Compact Alg: finrank commutant
-- statement:
--   The Compact Alg construction uses the finrank commutant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L134-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebrasMaxCompactAndLeviInter.lean#L134-L175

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

theorem GlobalTheory.FlagMeas.CompactAlg.finrank_commutant {κ : Type} [Fintype κ] (J : Matrix (Fin n) (Fin n) ℂ) (hJ : J * J = 1)
    (e : κ → Matrix (Fin n) (Fin n) ℂ) (he : CompleteOrthogonalIdempotents e)
    (hσ : ∀ k, ∃ l, J * e k * J = e l) :
    (Module.finrank ℂ (commutant J e) : ℂ) = (1 / 2 : ℂ) * ∑ k, ((e k).trace ^ 2 + (J * e k).trace ^ 2) := by sorry
