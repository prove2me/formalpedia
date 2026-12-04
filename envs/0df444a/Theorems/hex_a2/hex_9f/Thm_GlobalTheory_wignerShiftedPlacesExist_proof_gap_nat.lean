-- Prove2me | Theorems.hex_a2.hex_9f.Thm_GlobalTheory_wignerShiftedPlacesExist_proof_gap_nat
-- name    : GlobalTheory.wignerShiftedPlacesExist_proof.gap_nat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:02:01.420497+00:00
-- url     : https://prove2.me/theorems/a29fba00-4fe4-5f59-8089-ef9ec8f0c321
-- title:
--   wigner Shifted Places Exist proof: gap nat
-- statement:
--   The wigner Shifted Places Exist proof construction uses the gap nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WignerShiftedPlacesExistProof.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WignerShiftedPlacesExistProof.lean#L19-L30

import Mathlib
import Definitions.hex_b9.hex_f0.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ShiftExists
import Definitions.hex_f3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerMapsThreePlacesExistsStatement
import Definitions.hex_3d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedTypesLowerBound
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WithRightAction
import Definitions.hex_54.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerShiftedPlacesExistProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutBP2
open GlobalTheory GlobalTheory.wignerShiftedPlacesExist_proof

theorem GlobalTheory.wignerShiftedPlacesExist_proof.gap_nat {P : M.Par} (h : P.OK) (i : ℕ) (hi : i ∈ Finset.Icc 1 (P.k - 1)) :
    ∃ N : ℕ, P.u' i - P.u' (i + 1) = (N : ℝ) + 1 := by sorry
