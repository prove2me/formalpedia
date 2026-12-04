-- Prove2me | Theorems.hex_88.hex_29.Thm_P2M_GlobalTheory_UnramReps_exists_residue_reps__9b5e68ff45f2
-- name    : P2M_GlobalTheory_UnramReps_exists_residue_reps__9b5e68ff45f2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:54:00.167404+00:00
-- url     : https://prove2.me/theorems/8829ec91-d310-528d-9f95-71abe7f3963d
-- title:
--   P2 M Global Theory Unram Reps exists residue reps  9b5e68ff45f2: P2 M Global Theory Unram Reps exists residue reps  9b5e68ff45f2
-- statement:
--   The P2 M Global Theory Unram Reps exists residue reps  9b5e68ff45f2 construction uses the P2 M Global Theory Unram Reps exists residue reps  9b5e68ff45f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteRepresentativesModUniformizerPow.lean#L24-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteRepresentativesModUniformizerPow.lean#L24-L54

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_eb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteRepresentativesModUniformizerPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnramReps
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem P2M_GlobalTheory_UnramReps_exists_residue_reps__9b5e68ff45f2 {q : ℕ} (hq : 2 ≤ q)
    (hcard : Nat.card ((Valued.v : Valuation L (WithZero (Multiplicative ℤ))).integer ⧸
      IsLocalRing.maximalIdeal (Valued.v : Valuation L (WithZero (Multiplicative ℤ))).valuationSubring) = q ^ 2) :
    ∃ R : Finset L, (∀ r ∈ R, r ∈ Formalism.UG.intL L) ∧ ∀ x ∈ Formalism.UG.intL L, ∃ r ∈ R,
      (Valued.v : Valuation L (WithZero (Multiplicative ℤ))) (x - r) < 1 := by sorry

alias «GlobalTheory».«UnramReps».«exists_residue_reps'» := P2M_GlobalTheory_UnramReps_exists_residue_reps__9b5e68ff45f2
