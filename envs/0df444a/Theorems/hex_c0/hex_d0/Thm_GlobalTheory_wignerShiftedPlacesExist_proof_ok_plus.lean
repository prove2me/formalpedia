-- Prove2me | Theorems.hex_c0.hex_d0.Thm_GlobalTheory_wignerShiftedPlacesExist_proof_ok_plus
-- name    : GlobalTheory.wignerShiftedPlacesExist_proof.ok_plus
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:03:57.363061+00:00
-- url     : https://prove2.me/theorems/c0d05b91-5ebb-554e-88a6-fe21f9358514
-- title:
--   wigner Shifted Places Exist proof: ok plus
-- statement:
--   The wigner Shifted Places Exist proof construction uses the ok plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WignerShiftedPlacesExistProof.lean#L32-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WignerShiftedPlacesExistProof.lean#L32-L64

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

theorem GlobalTheory.wignerShiftedPlacesExist_proof.ok_plus {P : M.Par} (h : P.OK) (l n₀ : ℕ) (he : ∀ i ∈ Finset.Icc 1 P.k, P.u i = P.u' i)
    (hg : 2 * (n₀ : ℝ) + 1 ≤ P.u' l - P.u' (l + 1)) :
    (shP P P.u (Function.update P.u' (l + 1) (P.u' (l + 1) + (n₀ : ℝ)))).OK := by sorry
