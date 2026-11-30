-- Prove2me | Theorems.hex_52.hex_b6.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_ar_swap
-- name    : Formalism.MainNotions.G.ExtremalProjector.cn_ar_swap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:35:09.025436+00:00
-- url     : https://prove2.me/theorems/52b624fe-9639-502c-b9a4-961889f0677d
-- title:
--   Extremal Projector: cn ar swap
-- statement:
--   The Extremal Projector construction uses the cn ar swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNOOfNormal.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnNOOfNormal.lean#L79-L89

import Definitions.hex_06.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}
set_option maxHeartbeats 1600000

theorem Formalism.MainNotions.G.ExtremalProjector.cn_ar_swap {p P Q R P' Q' R' x y z a b c d : ℕ} (hxy : x < y) (hyz : y < z) (h1 : a ≠ c) (h2 : a ≠ d)
    (h3 : b ≠ c) (h4 : b ≠ d) (o : (P < Q ∧ Q < R) ∨ (R < Q ∧ Q < P))
    (p1 : (x = a ∧ y = b ∧ P = p ∧ P' = p + 1) ∨ (x = c ∧ y = d ∧ P = p + 1 ∧ P' = p) ∨
      (¬ (x = a ∧ y = b) ∧ ¬ (x = c ∧ y = d) ∧ P' = P ∧ (P < p ∨ p + 2 ≤ P)))
    (p2 : (x = a ∧ z = b ∧ Q = p ∧ Q' = p + 1) ∨ (x = c ∧ z = d ∧ Q = p + 1 ∧ Q' = p) ∨
      (¬ (x = a ∧ z = b) ∧ ¬ (x = c ∧ z = d) ∧ Q' = Q ∧ (Q < p ∨ p + 2 ≤ Q)))
    (p3 : (y = a ∧ z = b ∧ R = p ∧ R' = p + 1) ∨ (y = c ∧ z = d ∧ R = p + 1 ∧ R' = p) ∨
      (¬ (y = a ∧ z = b) ∧ ¬ (y = c ∧ z = d) ∧ R' = R ∧ (R < p ∨ p + 2 ≤ R))) :
    (P' < Q' ∧ Q' < R') ∨ (R' < Q' ∧ Q' < P') := by sorry
