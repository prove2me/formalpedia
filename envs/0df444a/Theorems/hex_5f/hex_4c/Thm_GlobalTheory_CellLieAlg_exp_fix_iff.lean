-- Prove2me | Theorems.hex_5f.hex_4c.Thm_GlobalTheory_CellLieAlg_exp_fix_iff
-- name    : GlobalTheory.CellLieAlg.exp_fix_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:20:14.684334+00:00
-- url     : https://prove2.me/theorems/5f4c40f6-277d-5e02-af91-e349f4952296
-- title:
--   Cell Lie Alg: exp fix iff
-- statement:
--   The Cell Lie Alg construction uses the exp fix iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraBesselModelMiddleUnitaryEntries.lean#L106-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraBesselModelMiddleUnitaryEntries.lean#L106-L118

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

theorem GlobalTheory.CellLieAlg.exp_fix_iff {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) :
    (∀ t : ℝ, NormedSpace.exp ((t : ℂ) • X) *ᵥ bvec j = bvec j) ↔ ∀ i, X i j = 0 := by sorry
