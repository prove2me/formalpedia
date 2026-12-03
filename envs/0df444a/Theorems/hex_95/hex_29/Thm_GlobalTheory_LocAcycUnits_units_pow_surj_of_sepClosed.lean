-- Prove2me | Theorems.hex_95.hex_29.Thm_GlobalTheory_LocAcycUnits_units_pow_surj_of_sepClosed
-- name    : GlobalTheory.LocAcycUnits.units_pow_surj_of_sepClosed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:22:05.656022+00:00
-- url     : https://prove2.me/theorems/9529df73-6308-59df-952c-085b17f562b4
-- title:
--   Loc Acyc Units: units pow surj of sep Closed
-- statement:
--   The Loc Acyc Units construction uses the units pow surj of sep Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitsLocalizationPowSurj.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitsLocalizationPowSurj.lean#L10-L19

import Mathlib
import Definitions.hex_6c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsLocalizationStrictHenselianEqConstMulUnitStatement
import Definitions.hex_20.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitPowEq
import Definitions.hex_74.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsLocalizationPowSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.LocAcycUnits
open Polynomial

theorem GlobalTheory.LocAcycUnits.units_pow_surj_of_sepClosed (O : Type) [CommRing O] [HenselianLocalRing O]
    [IsSepClosed (ResidueField O)] (q : ℕ) (hq : IsUnit (q : O)) (hq0 : 0 < q) (w : Oˣ) :
    ∃ v : Oˣ, v ^ q = w := by sorry
