-- Prove2me | Theorems.hex_6e.hex_32.Thm_GlobalTheory_LieFaithful_ker_eq_maximalIdeal_of_algHom
-- name    : GlobalTheory.LieFaithful.ker_eq_maximalIdeal_of_algHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:31:03.178695+00:00
-- url     : https://prove2.me/theorems/6e32bcc4-8308-4b3b-9d01-2be262ccd2fe
-- title:
--   Lie Faithful: ker eq maximal Ideal of alg Hom
-- statement:
--   The Lie Faithful construction uses the ker eq maximal Ideal of alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfCommuteDoubling.lean#L159-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfCommuteDoubling.lean#L159-L161

import Mathlib
import Definitions.hex_c7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfCommuteDoubling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFaithful
open IsLocalRing
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] (ev : R →ₐ[k] k)

theorem GlobalTheory.LieFaithful.ker_eq_maximalIdeal_of_algHom [IsLocalRing R] : RingHom.ker ev = maximalIdeal R := by sorry
