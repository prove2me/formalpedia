-- Prove2me | Theorems.hex_76.hex_82.Thm_GlobalTheory_HeckeFin_val_eq_one_of_sub_one
-- name    : GlobalTheory.HeckeFin.val_eq_one_of_sub_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:43:35.765055+00:00
-- url     : https://prove2.me/theorems/76823e10-0965-5f0c-9102-709bf196128f
-- title:
--   Hecke Fin: val eq one of sub one
-- statement:
--   The Hecke Fin construction uses the val eq one of sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharTrivialAtPlaceOfDegOneCofiniteTrivial.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharTrivialAtPlaceOfDegOneCofiniteTrivial.lean#L15-L18

import Mathlib
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIdeleCharLocalFactorizationStatement
import Definitions.hex_65.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticRingOfIntegersMulMemSpanOneGenStatement
import Definitions.hex_f4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsWeakApproxUnitFinitePlaceStatement
import Definitions.hex_4b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCongrModPowResidueDegreeOneFactorsStatement
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowValuationDivSubOneLeOfCongrStatement
import Definitions.hex_ec.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharTrivialAtPlaceOfDegOneCofiniteTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit
open GlobalTheory GlobalTheory.HeckeFin
variable {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem GlobalTheory.HeckeFin.val_eq_one_of_sub_one (v : Valuation K Γ) {a : K} {ε : Γ} (hε : ε < 1)
    (ha : v (a - 1) ≤ ε) : v a = 1 := by sorry
