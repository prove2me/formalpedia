-- Prove2me | Theorems.hex_5d.hex_70.Thm_GlobalTheory_HWL_Disc_summable_norm
-- name    : GlobalTheory.HWL.Disc.summable_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:21:22.942097+00:00
-- url     : https://prove2.me/theorems/5d70a684-a958-41a3-b6fa-39de08a54305
-- title:
--   Disc: summable norm
-- statement:
--   The Disc construction uses the summable norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L125-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L125-L130

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]
variable [IsUltrametricDist K]

theorem GlobalTheory.HWL.Disc.summable_norm {y a : K⟦X⟧} (hy : ‖constantCoeff y‖ < 1) (ha : SC a) (k : ℕ) :
    Summable fun m : ℕ => ‖coeff m a * coeff k (y ^ m)‖ := by sorry
