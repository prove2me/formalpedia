-- Prove2me | Theorems.hex_ca.hex_64.Thm_GlobalTheory_CellLieAlg_mem_lieE_iff
-- name    : GlobalTheory.CellLieAlg.mem_lieE_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:46:13.766869+00:00
-- url     : https://prove2.me/theorems/ca645f54-2bf7-4d97-8d32-57f9ba74e0da
-- title:
--   Cell Lie Alg: mem lie E iff
-- statement:
--   The Cell Lie Alg construction uses the mem lie E iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraBesselModelMiddleUnitaryEntries.lean#L11-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraBesselModelMiddleUnitaryEntries.lean#L11-L38

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellLieAlg

theorem GlobalTheory.CellLieAlg.mem_lieE_iff {m : ℕ} {S : Set (Matrix (Fin m) (Fin m) ℂ)} (P : Submodule ℝ (Matrix (Fin m) (Fin m) ℂ))
    (hP : ∀ X, X ∈ lieOf S ↔ X ∈ P) (x : EuclideanSpace ℝ (Fin m × Fin m × Bool)) :
    x ∈ lieE S ↔ unrealify x ∈ P := by sorry
