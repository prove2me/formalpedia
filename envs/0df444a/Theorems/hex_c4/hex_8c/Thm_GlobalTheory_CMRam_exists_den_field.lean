-- Prove2me | Theorems.hex_c4.hex_8c.Thm_GlobalTheory_CMRam_exists_den_field
-- name    : GlobalTheory.CMRam.exists_den_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:36:43.79821+00:00
-- url     : https://prove2.me/theorems/c48c8b20-54eb-565d-9c4c-ab05869fcc72
-- title:
--   CMRam: exists den field
-- statement:
--   The CMRam construction uses the exists den field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsInertiaLift.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsInertiaLift.lean#L16-L25

import Mathlib
import Definitions.hex_cc.hex_54.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_TorIsoId
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_f7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationIntegerLeOne
import Definitions.hex_f6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsInertiaLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.CMRam GlobalTheory.FieldSize
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CMRam

theorem GlobalTheory.CMRam.exists_den_field {E Ω : Type*} [Field E] [NumberField E] [Field Ω] (ι : E →+* Ω)
    (A : ValuationSubring Ω) {x : E} (hx : A.valuation (ι x) ≤ 1) :
    ∃ s t : 𝓞 E, A.valuation (ι s) = 1 ∧ (s : E) * x = t := by sorry
