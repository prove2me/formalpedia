-- Prove2me | Theorems.hex_67.hex_e7.Thm_GlobalTheory_SgInf_isCompact_closed_inter_opn_le
-- name    : GlobalTheory.SgInf.isCompact_closed_inter_opn_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:52:47.355431+00:00
-- url     : https://prove2.me/theorems/67e71acb-cd19-5f12-8f33-db8c59672951
-- title:
--   Sg Inf: is Compact closed inter opn le
-- statement:
--   The Sg Inf construction uses the is Compact closed inter opn le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCompactNormBoundedBesselClosedSubgroup.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCompactNormBoundedBesselClosedSubgroup.lean#L11-L21

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_4e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf
open scoped Matrix.Norms.L2Operator

theorem GlobalTheory.SgInf.isCompact_closed_inter_opn_le {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℂ)) (hS : IsClosed S)
    (R : ℝ) : IsCompact {g | g ∈ S ∧ opn g ≤ R} := by sorry
