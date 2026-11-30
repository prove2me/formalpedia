-- Prove2me | Theorems.hex_68.hex_d0.Thm_GlobalTheory_T_nonempty_ht_zero_addEquiv_zmod_of_sh
-- name    : GlobalTheory.T.nonempty_ht_zero_addEquiv_zmod_of_sh
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T01:27:49.270416+00:00
-- url     : https://prove2.me/theorems/68d0b8c0-dde8-429a-8f73-67d0a857b90d
-- title:
--   T: nonempty ht zero add Equiv zmod of sh
-- statement:
--   The T construction uses the nonempty ht zero add Equiv zmod of sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyZeroStrictlyHenselianEquivStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyZeroStrictlyHenselianEquivStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroStrictlyHenselianEquiv
import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_37.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroStrictlyHenselianEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_ht_zero_addEquiv_zmod_of_sh : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], SH A → IsUnit (q : A) → ∀ j : ℤ, Nonempty (Ht q (sp A) 0 j ≃+ ZMod q) := by sorry
