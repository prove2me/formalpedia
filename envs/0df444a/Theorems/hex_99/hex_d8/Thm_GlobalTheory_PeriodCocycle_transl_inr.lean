-- Prove2me | Theorems.hex_99.hex_d8.Thm_GlobalTheory_PeriodCocycle_transl_inr
-- name    : GlobalTheory.PeriodCocycle.transl_inr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:48:57.264844+00:00
-- url     : https://prove2.me/theorems/99d84338-d368-4d68-a612-8acffff1f329
-- title:
--   Period Cocycle: transl inr
-- statement:
--   The Period Cocycle construction uses the transl inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveCocycleNormalizedTrivial.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveCocycleNormalizedTrivial.lean#L20-L26

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_f1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceSymmetricFamilyStatement
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleZeroOfGeneratorsStatement
import Definitions.hex_b0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleNormalizedTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.PeriodCocycle

theorem GlobalTheory.PeriodCocycle.transl_inr {g : ℕ} {E : Type} (τ : E → Matrix (Fin g) (Fin g) ℂ) (i : Fin g) (P : Pt E g) :
    transl τ (Pi.single (Sum.inr i) (1 : ℝ)) P = (P.1, P.2 + Pi.single i 1) := by sorry
