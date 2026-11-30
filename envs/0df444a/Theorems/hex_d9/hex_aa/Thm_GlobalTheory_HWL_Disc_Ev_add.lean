-- Prove2me | Theorems.hex_d9.hex_aa.Thm_GlobalTheory_HWL_Disc_Ev_add
-- name    : GlobalTheory.HWL.Disc.Ev.add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:18:19.662967+00:00
-- url     : https://prove2.me/theorems/d9aaa8c6-d4f8-4d3a-a558-c465e2d89df1
-- title:
--   Ev: add
-- statement:
--   The Ev construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L67-L68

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

theorem GlobalTheory.HWL.Disc.Ev.add {y a b e f : K⟦X⟧} (he : Ev y a e) (hf : Ev y b f) : Ev y (a + b) (e + f) := by sorry
