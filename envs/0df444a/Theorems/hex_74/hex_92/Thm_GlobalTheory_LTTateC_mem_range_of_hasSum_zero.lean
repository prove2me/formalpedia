-- Prove2me | Theorems.hex_74.hex_92.Thm_GlobalTheory_LTTateC_mem_range_of_hasSum_zero
-- name    : GlobalTheory.LTTateC.mem_range_of_hasSum_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:50:52.162246+00:00
-- url     : https://prove2.me/theorems/7492eb66-2867-5a00-b35d-246a6d1db7c7
-- title:
--   LTTate C: mem range of has Sum zero
-- statement:
--   The LTTate C construction uses the mem range of has Sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L53-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L53-L73

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LTTateC.mem_range_of_hasSum_zero (L : FinExt l) (G : PowerSeries ↥(OL L)) (k : ℕ)
    (hk : IsUnit (PowerSeries.coeff k G)) {y : ℂ_[l]} (hy : ‖y‖ < 1)
    (h : HasSum (fun i => intToC L (PowerSeries.coeff i G) * y ^ i) 0) :
    ∃ z : Om l, (z : ℂ_[l]) = y := by sorry
