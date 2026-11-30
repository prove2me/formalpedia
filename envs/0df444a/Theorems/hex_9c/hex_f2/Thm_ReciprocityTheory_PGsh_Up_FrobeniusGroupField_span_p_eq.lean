-- Prove2me | Theorems.hex_9c.hex_f2.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_span_p_eq
-- name    : ReciprocityTheory.PGsh.Up.FrobeniusGroupField.span_p_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T11:05:48.942431+00:00
-- url     : https://prove2.me/theorems/9cf247ed-5e9c-446f-ac5b-45b4e14c4590
-- title:
--   Frobenius Group Field: span p eq
-- statement:
--   The Frobenius Group Field construction uses the span p eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/IsAdicCompleteOfBasis.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/IsAdicCompleteOfBasis.lean#L57-L59

import Mathlib
import Definitions.hex_ab.hex_29.Def_ReciprocityTheory_DualLattices_IsAdicCompleteOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Up.FrobeniusGroupField
variable {p : ℕ} [hp : Fact p.Prime]

theorem ReciprocityTheory.PGsh.Up.FrobeniusGroupField.span_p_eq (S : Type) [CommRing S] [Algebra ℤ_[p] S] :
    (maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] S) = Ideal.span {(p : S)} := by sorry
