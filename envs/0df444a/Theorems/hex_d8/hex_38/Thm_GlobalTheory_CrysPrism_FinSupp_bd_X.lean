-- Prove2me | Theorems.hex_d8.hex_38.Thm_GlobalTheory_CrysPrism_FinSupp_bd_X
-- name    : GlobalTheory.CrysPrism.FinSupp.bd_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:50.718926+00:00
-- url     : https://prove2.me/theorems/d838118b-a140-5da6-a201-00f1fd156628
-- title:
--   Fin Supp: bd X
-- statement:
--   The Fin Supp construction uses the bd X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPowMemFiniteSupportDoublePowerSeries.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusPowMemFiniteSupportDoublePowerSeries.lean#L43-L48

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_f3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPowMemFiniteSupportDoublePowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.FinSupp
variable {K : Type} [CommRing K]

theorem GlobalTheory.CrysPrism.FinSupp.bd_X : Bd 1 (X : K⟦X⟧⟦X⟧) := by sorry
