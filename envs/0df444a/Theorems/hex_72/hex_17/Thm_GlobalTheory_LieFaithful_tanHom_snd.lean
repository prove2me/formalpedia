-- Prove2me | Theorems.hex_72.hex_17.Thm_GlobalTheory_LieFaithful_tanHom_snd
-- name    : GlobalTheory.LieFaithful.tanHom_snd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:45:56.928528+00:00
-- url     : https://prove2.me/theorems/7217de6a-b8f1-48c5-9a05-ce5389e1ff54
-- title:
--   Lie Faithful: tan Hom snd
-- statement:
--   The Lie Faithful construction uses the tan Hom snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfCommuteDoubling.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfCommuteDoubling.lean#L147-L149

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

theorem GlobalTheory.LieFaithful.tanHom_snd (lam : (RingHom.ker ev).Cotangent →ₗ[k] k) (x : R) :
    (tanHom ev lam x).snd = lam (cotPart ev x) := by sorry
