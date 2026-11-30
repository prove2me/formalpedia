-- Prove2me | Theorems.hex_ac.hex_01.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_inertFrob_pow_snd_514212c14d17
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_inertFrob_pow_snd_514212c14d17
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:54:00.309738+00:00
-- url     : https://prove2.me/theorems/ac01ef7a-812b-5eca-81b9-9ebbbddfcc65
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B inert Frob pow snd 514212c14d17: P2 M Ground Theory Heights  Heights Theorem B inert Frob pow snd 514212c14d17
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B inert Frob pow snd 514212c14d17 construction uses the P2 M Ground Theory Heights  Heights Theorem B inert Frob pow snd 514212c14d17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PKaPInert.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PKaPInert.lean#L23-L29

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_59.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PKaPInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open Finset

theorem P2M_GroundTheory_Heights__Heights_TheoremB_inertFrob_pow_snd_514212c14d17 {d : IndexData} {φ : Equiv.Perm (Emb d)} (hφ : IsFrobLike d φ)
    (hi : IsInertFrob d φ) (e : Emb d) (n : ℕ) : ((φ ^ n) e).2 = (e.2 ^^ decide (Odd n)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«inertFrob_pow_snd» := P2M_GroundTheory_Heights__Heights_TheoremB_inertFrob_pow_snd_514212c14d17
