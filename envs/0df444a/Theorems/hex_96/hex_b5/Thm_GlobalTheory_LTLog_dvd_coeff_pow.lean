-- Prove2me | Theorems.hex_96.hex_b5.Thm_GlobalTheory_LTLog_dvd_coeff_pow
-- name    : GlobalTheory.LTLog.dvd_coeff_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:24:53.882166+00:00
-- url     : https://prove2.me/theorems/96b5751a-0ee9-57bb-9095-4499a50b7b29
-- title:
--   LTLog: dvd coeff pow
-- statement:
--   The LTLog construction uses the dvd coeff pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L174-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffMapEqZero.lean#L174-L185

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
variable [Finite (IsLocalRing.ResidueField A)]
include hf
omit [Finite (IsLocalRing.ResidueField A)]

theorem GlobalTheory.LTLog.dvd_coeff_pow (m k : ℕ) (hk : k ≠ Nat.card (IsLocalRing.ResidueField A) * m) :
    π ∣ PowerSeries.coeff k (f ^ m) := by sorry
