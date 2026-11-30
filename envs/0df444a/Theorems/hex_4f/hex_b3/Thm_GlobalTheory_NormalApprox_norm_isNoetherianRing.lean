-- Prove2me | Theorems.hex_4f.hex_b3.Thm_GlobalTheory_NormalApprox_norm_isNoetherianRing
-- name    : GlobalTheory.NormalApprox.norm_isNoetherianRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:01:06.108878+00:00
-- url     : https://prove2.me/theorems/4fb3da91-30d4-51d7-a400-15722580b3a6
-- title:
--   Normal Approx: norm is Noetherian Ring
-- statement:
--   The Normal Approx construction uses the norm is Noetherian Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L127-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L127-L132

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
variable {T : Type} [CommRing T] [IsDomain T] (S : Finset T)

theorem GlobalTheory.NormalApprox.norm_isNoetherianRing [IsIntegrallyClosed T] : IsNoetherianRing (norm S) := by sorry
