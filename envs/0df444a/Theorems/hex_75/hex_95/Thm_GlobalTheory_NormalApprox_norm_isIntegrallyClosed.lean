-- Prove2me | Theorems.hex_75.hex_95.Thm_GlobalTheory_NormalApprox_norm_isIntegrallyClosed
-- name    : GlobalTheory.NormalApprox.norm_isIntegrallyClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:05:14.112948+00:00
-- url     : https://prove2.me/theorems/7595d08c-0a39-4f41-a2de-893382c2e7d2
-- title:
--   Normal Approx: norm is Integrally Closed
-- statement:
--   The Normal Approx construction uses the norm is Integrally Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L134-L137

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

theorem GlobalTheory.NormalApprox.norm_isIntegrallyClosed [IsIntegrallyClosed T] : IsIntegrallyClosed (norm S) := by sorry
