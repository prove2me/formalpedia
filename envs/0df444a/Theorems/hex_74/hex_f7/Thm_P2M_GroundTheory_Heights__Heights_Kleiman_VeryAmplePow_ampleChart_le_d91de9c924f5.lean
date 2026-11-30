-- Prove2me | Theorems.hex_74.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_ampleChart_le_d91de9c924f5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_ampleChart_le_d91de9c924f5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:40:39.194558+00:00
-- url     : https://prove2.me/theorems/74f7a1c8-1ef1-48aa-b319-f6567cd08495
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow ample Chart le d91de9c924f5: P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow ample Chart le d91de9c924f5
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow ample Chart le d91de9c924f5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow ample Chart le d91de9c924f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmplePow.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmplePow.lean#L46-L54

import Mathlib
import Definitions.hex_1e.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmplePowSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_d3.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmplePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmplePow
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_ampleChart_le_d91de9c924f5 {H : SubSystem S x Ω} {r j : ℕ} {h : Fin (r + 1) → Ω}
    (hH : ∀ l I, h l ∈ H.sub I) (w : Fin (j + 1) → Fin (r + 1)) (I : Chart x) :
    ampleChart H 1 (h (w 0)) I ⊆ ampleChart (H.pow (j + 1)) 1 (mono h w) I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmplePow».«ampleChart_le» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_ampleChart_le_d91de9c924f5
