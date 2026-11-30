-- Prove2me | Theorems.hex_56.hex_07.Thm_GlobalTheory_TameDifferent_pow_dvd_differentIdeal_iff_pow_succ_dvd_map
-- name    : GlobalTheory.TameDifferent.pow_dvd_differentIdeal_iff_pow_succ_dvd_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:56.776997+00:00
-- url     : https://prove2.me/theorems/560742ba-bf90-54ae-9729-cdd94d4abd79
-- title:
--   Tame Different: pow dvd different Ideal iff pow succ dvd map
-- statement:
--   The Tame Different construction uses the pow dvd different Ideal iff pow succ dvd map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdDifferentIdealIffPowSuccDvdMap.lean#L227-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdDifferentIdealIffPowSuccDvdMap.lean#L227-L289

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.TameDifferent
open nonZeroDivisors
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem GlobalTheory.TameDifferent.pow_dvd_differentIdeal_iff_pow_succ_dvd_map : ∀ (A B : Type) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
    [Module.IsTorsionFree A B] [CharZero (IsLocalRing.ResidueField A)] (Q : Ideal B) [Q.IsMaximal]
    [Q.LiesOver (IsLocalRing.maximalIdeal A)] (n : ℕ),
    Q ^ n ∣ differentIdeal A B ↔ Q ^ (n + 1) ∣ (IsLocalRing.maximalIdeal A).map (algebraMap A B) := by sorry
