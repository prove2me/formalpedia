-- Prove2me | Theorems.hex_c9.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_map_coordIdeal_int_a60b8fca8f13
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_map_coordIdeal_int_a60b8fca8f13
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:48.017909+00:00
-- url     : https://prove2.me/theorems/c9311303-5972-50b5-80c6-460a5ef6cca7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act map coord Ideal int a60b8fca8f13: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act map coord Ideal int a60b8fca8f13
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act map coord Ideal int a60b8fca8f13 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Mat Act map coord Ideal int a60b8fca8f13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L70-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegMatAct.lean#L70-L93

import Mathlib
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_2c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegMatAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegMatAct
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]
omit [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_map_coordIdeal_int_a60b8fca8f13 (x : J → Ω) :
    (coordIdeal ℤ x).map (MvPolynomial.map (Int.castRingHom ℚ)) = coordIdeal ℚ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenDegMatAct».«map_coordIdeal_int» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_map_coordIdeal_int_a60b8fca8f13
