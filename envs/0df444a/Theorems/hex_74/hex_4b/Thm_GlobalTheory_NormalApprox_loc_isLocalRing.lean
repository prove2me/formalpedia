-- Prove2me | Theorems.hex_74.hex_4b.Thm_GlobalTheory_NormalApprox_loc_isLocalRing
-- name    : GlobalTheory.NormalApprox.loc_isLocalRing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:03:13.165151+00:00
-- url     : https://prove2.me/theorems/744b20aa-71ce-4b10-b676-53c289cf940a
-- title:
--   Normal Approx: loc is Local Ring
-- statement:
--   The Normal Approx construction uses the loc is Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L184-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean#L184-L190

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

theorem GlobalTheory.NormalApprox.loc_isLocalRing [IsLocalRing T] (S : Finset T) : IsLocalRing (loc S) := by sorry
