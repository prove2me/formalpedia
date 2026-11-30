-- Prove2me | Theorems.hex_4a.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_card_quotient_succ_d2869e8a72dd
-- name    : P2M_GroundTheory_Heights__Heights_card_quotient_succ_d2869e8a72dd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:56:27.762114+00:00
-- url     : https://prove2.me/theorems/4a8b8768-19ca-5dba-b02a-4cee77282423
-- title:
--   P2 M Ground Theory Heights  Heights card quotient succ d2869e8a72dd: P2 M Ground Theory Heights  Heights card quotient succ d2869e8a72dd
-- statement:
--   The P2 M Ground Theory Heights  Heights card quotient succ d2869e8a72dd construction uses the P2 M Ground Theory Heights  Heights card quotient succ d2869e8a72dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L48-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L48-L81

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_card_quotient_succ_d2869e8a72dd {r : ℕ} (E : Submodule (𝓞 K) (Fin (r + 1) → 𝓞 K)) :
    Nat.card ((Fin (r + 1) → 𝓞 K) ⧸ E) =
      Nat.card ((Fin r → 𝓞 K) ⧸ E.comap (consZero r)) *
        Nat.card (𝓞 K ⧸ E.map (LinearMap.proj 0)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«card_quotient_succ» := P2M_GroundTheory_Heights__Heights_card_quotient_succ_d2869e8a72dd
