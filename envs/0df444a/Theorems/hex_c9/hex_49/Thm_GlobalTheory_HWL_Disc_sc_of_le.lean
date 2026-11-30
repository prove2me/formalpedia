-- Prove2me | Theorems.hex_c9.hex_49.Thm_GlobalTheory_HWL_Disc_sc_of_le
-- name    : GlobalTheory.HWL.Disc.sc_of_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:20:52.665563+00:00
-- url     : https://prove2.me/theorems/c949152a-0837-4b92-82ea-f533cac9d547
-- title:
--   Disc: sc of le
-- statement:
--   The Disc construction uses the sc of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L33-L41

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

theorem GlobalTheory.HWL.Disc.sc_of_le {a : K⟦X⟧} (n : ℕ) (h : ∀ k, ‖coeff k a‖ ≤ ((k : ℝ) + 1) ^ n) : SC a := by sorry
