-- Prove2me | Theorems.hex_c2.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_cons_b5d5a12597eb
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_cons_b5d5a12597eb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:55:30.719801+00:00
-- url     : https://prove2.me/theorems/c28ea599-8675-5242-8c22-413f237fd487
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow mono cons b5d5a12597eb: P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow mono cons b5d5a12597eb
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow mono cons b5d5a12597eb construction uses the P2 M Ground Theory Heights  Heights Kleiman Very Ample Pow mono cons b5d5a12597eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmplePow.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PVeryAmplePow.lean#L42-L44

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_cons_b5d5a12597eb {r j : ℕ} (h : Fin (r + 1) → Ω) (v : Fin (r + 1)) (t : Fin j → Fin (r + 1)) :
    mono h (Fin.cons v t : Fin (j + 1) → Fin (r + 1)) = h v * mono h t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«VeryAmplePow».«mono_cons» := P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_cons_b5d5a12597eb
