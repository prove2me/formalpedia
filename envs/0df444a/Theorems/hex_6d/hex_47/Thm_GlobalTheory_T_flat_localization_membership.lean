-- Prove2me | Theorems.hex_6d.hex_47.Thm_GlobalTheory_T_flat_localization_membership
-- name    : GlobalTheory.T.flat_localization_membership
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:19:07.381166+00:00
-- url     : https://prove2.me/theorems/6d478702-ede0-5125-8038-86bd2ab03b6a
-- title:
--   T: flat localization membership
-- statement:
--   The T construction uses the flat localization membership property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatLocalizationMembership.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatLocalizationMembership.lean#L5-L6

import Mathlib
import Definitions.hex_8a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorInvolutionAlgebraProperties
import Mathlib
import Definitions.hex_7c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalizationMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_localization_membership : ∀ (B D : Type) [CommRing B] [CommRing D] [Algebra B D] [Module.Flat B D] (Q : Ideal D) [Q.IsPrime] (f b : B), algebraMap B (Localization.AtPrime Q) b ∈ Ideal.span {algebraMap B (Localization.AtPrime Q) f} → ∃ s : B, s ∉ Q.comap (algebraMap B D) ∧ s * b ∈ Ideal.span {f} := by sorry
