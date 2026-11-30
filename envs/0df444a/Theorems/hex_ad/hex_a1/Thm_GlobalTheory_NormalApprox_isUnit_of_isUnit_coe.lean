-- Prove2me | Theorems.hex_ad.hex_a1.Thm_GlobalTheory_NormalApprox_isUnit_of_isUnit_coe
-- name    : GlobalTheory.NormalApprox.isUnit_of_isUnit_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:10.303428+00:00
-- url     : https://prove2.me/theorems/ada19b22-0345-5094-b2ed-dcf313b43f05
-- title:
--   Normal Approx: is Unit of is Unit coe
-- statement:
--   The Normal Approx construction uses the is Unit of is Unit coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L173-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L173-L182

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.NormalApprox
variable {T : Type} [CommRing T] [IsDomain T]

theorem GlobalTheory.NormalApprox.isUnit_of_isUnit_coe (S : Finset T) (x : loc S) (hx : IsUnit (x : T)) : IsUnit x := by sorry
