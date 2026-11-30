-- Prove2me | Theorems.hex_51.hex_46.Thm_GlobalTheory_HWL_Disc_exists_ev
-- name    : GlobalTheory.HWL.Disc.exists_ev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:16:32.290265+00:00
-- url     : https://prove2.me/theorems/5146f998-53ca-5dc2-b3e6-e5d60f8d28d3
-- title:
--   Disc: exists ev
-- statement:
--   The Disc construction uses the exists ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L134-L136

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
variable [CompleteSpace K]

theorem GlobalTheory.HWL.Disc.exists_ev {y a : K⟦X⟧} (hy : ‖constantCoeff y‖ < 1) (ha : SC a) : ∃ e, Ev y a e := by sorry
