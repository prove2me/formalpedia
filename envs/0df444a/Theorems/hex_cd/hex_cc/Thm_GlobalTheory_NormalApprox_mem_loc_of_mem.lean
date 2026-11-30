-- Prove2me | Theorems.hex_cd.hex_cc.Thm_GlobalTheory_NormalApprox_mem_loc_of_mem
-- name    : GlobalTheory.NormalApprox.mem_loc_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:05:18.959525+00:00
-- url     : https://prove2.me/theorems/cdcc0cc7-680b-4bf0-a9be-23c25685d885
-- title:
--   Normal Approx: mem loc of mem
-- statement:
--   The Normal Approx construction uses the mem loc of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L170-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L170-L171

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

theorem GlobalTheory.NormalApprox.mem_loc_of_mem (S : Finset T) {x : T} (hx : x ∈ S) : x ∈ loc S := by sorry
