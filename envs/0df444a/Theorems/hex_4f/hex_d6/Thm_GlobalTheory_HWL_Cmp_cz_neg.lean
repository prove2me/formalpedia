-- Prove2me | Theorems.hex_4f.hex_d6.Thm_GlobalTheory_HWL_Cmp_cz_neg
-- name    : GlobalTheory.HWL.Cmp.cz_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:48:22.725498+00:00
-- url     : https://prove2.me/theorems/4fd62ce1-3659-5a81-a8d8-eb4fb4569112
-- title:
--   Cmp: cz neg
-- statement:
--   The Cmp construction uses the cz neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesTransport.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesTransport.lean#L16-L17

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_5d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Matrix
variable {L : Type} [Field L]

theorem GlobalTheory.HWL.Cmp.cz_neg (f : PowerSeries L) {k : ℤ} (hk : k < 0) : cz f k = 0 := by sorry
