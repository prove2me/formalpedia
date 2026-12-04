-- Prove2me | Theorems.hex_50.hex_5f.Thm_GlobalTheory_Fon_completedLocalizedPowerSeries_dense_clearDenominators
-- name    : GlobalTheory.Fon.completedLocalizedPowerSeries_dense_clearDenominators
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:18:18.339569+00:00
-- url     : https://prove2.me/theorems/505f651a-6520-54e9-b113-f41b227b37c7
-- title:
--   Fon: completed Localized Power Series dense clear Denominators
-- statement:
--   The Fon construction uses the completed Localized Power Series dense clear Denominators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CyclotomicFrobeniusPowerSeriesXEqMulQuotient.lean#L294-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CyclotomicFrobeniusPowerSeriesXEqMulQuotient.lean#L294-L300

import Mathlib
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism Formalism.BasicNotions
open GlobalTheory GlobalTheory.Fon
variable (l : ℕ)
variable {l}
variable (l) (R : Type) [CommRing R]
variable {l R}

theorem GlobalTheory.Fon.completedLocalizedPowerSeries_dense_clearDenominators (x : completedLocalizedPowerSeriesRing l R) (k : ℕ) :
    ∃ (a : R⟦X⟧) (m : ℕ), (l : completedLocalizedPowerSeriesRing l R) ^ k ∣ x * ιE l R (X ^ m) - ιE l R a := by sorry
