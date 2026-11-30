-- Prove2me | Theorems.hex_d5.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_mem_54d5c115769d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_mem_54d5c115769d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:04:31.550847+00:00
-- url     : https://prove2.me/theorems/d56500b4-6e71-5b61-b7a0-f962815b8db5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow mono mem 54d5c115769d: P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow mono mem 54d5c115769d
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow mono mem 54d5c115769d construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow mono mem 54d5c115769d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmplePow.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmplePow.lean#L32-L36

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_mem_54d5c115769d {H : SubSystem S x Ω} {r j : ℕ} {h : Fin (r + 1) → Ω}
    (hH : ∀ l I, h l ∈ H.sub I) (w : Fin j → Fin (r + 1)) (I : Chart x) :
    mono h w ∈ H.sub I ^ j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmplePow».«mono_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_mem_54d5c115769d
