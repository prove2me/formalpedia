-- Prove2me | Theorems.hex_52.hex_b8.Thm_GlobalTheory_Cyc_act_X
-- name    : GlobalTheory.Cyc.act_X
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:23:59.836959+00:00
-- url     : https://prove2.me/theorems/52b87bdd-affa-5db0-a860-3a0b9952fa33
-- title:
--   Cyc: act X
-- statement:
--   The Cyc construction uses the act X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPowerSeriesAlgHomActionLaws.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPowerSeriesAlgHomActionLaws.lean#L16-L16

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O]

theorem GlobalTheory.Cyc.act_X (c : ℤ_[l]) : act l O c PowerSeries.X = cyc l O c := by sorry
