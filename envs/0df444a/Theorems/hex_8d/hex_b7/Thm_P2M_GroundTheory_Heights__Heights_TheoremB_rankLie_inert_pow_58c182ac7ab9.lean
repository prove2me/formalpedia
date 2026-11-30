-- Prove2me | Theorems.hex_8d.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_rankLie_inert_pow_58c182ac7ab9
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_rankLie_inert_pow_58c182ac7ab9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:07.002703+00:00
-- url     : https://prove2.me/theorems/8db7d266-1ce9-4dbc-bb5d-eaf27acb0504
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B rank Lie inert pow 58c182ac7ab9: P2 M Ground Theory Heights  Heights Theorem B rank Lie inert pow 58c182ac7ab9
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B rank Lie inert pow 58c182ac7ab9 construction uses the P2 M Ground Theory Heights  Heights Theorem B rank Lie inert pow 58c182ac7ab9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PKaPInert.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PKaPInert.lean#L31-L36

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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_rankLie_inert_pow_58c182ac7ab9 {d : IndexData} {φ : Equiv.Perm (Emb d)} (hφ : IsFrobLike d φ)
    (hi : IsInertFrob d φ) (τ : Fin d.f) (n : ℕ) :
    rankLie d ((φ ^ (n + 1)) (τ, false)) = if Odd n then d.j else d.N - d.j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«rankLie_inert_pow» := P2M_GroundTheory_Heights__Heights_TheoremB_rankLie_inert_pow_58c182ac7ab9
