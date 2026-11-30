-- Prove2me | Theorems.hex_5a.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Bridge_intNum_map_eq_geoNum_hyps_06c9c872cf2c
-- name    : P2M_GroundTheory_Heights__Heights_Bridge_intNum_map_eq_geoNum_hyps_06c9c872cf2c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:41:25.71255+00:00
-- url     : https://prove2.me/theorems/5ae47cee-e0ee-5aec-8015-d488d5448d44
-- title:
--   P2 M Ground Theory Heights  Heights Bridge int Num map eq geo Num hyps 06c9c872cf2c: P2 M Ground Theory Heights  Heights Bridge int Num map eq geo Num hyps 06c9c872cf2c
-- statement:
--   The P2 M Ground Theory Heights  Heights Bridge int Num map eq geo Num hyps 06c9c872cf2c construction uses the P2 M Ground Theory Heights  Heights Bridge int Num map eq geo Num hyps 06c9c872cf2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightComparison/GeoNum.lean#L247-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightComparison/GeoNum.lean#L247-L273

import Mathlib
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_2d.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PIntNumPoint
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Bridge
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.FieldNumbers ReciprocityTheory.ChartRestriction.G
noncomputable section
open GeoNum

theorem P2M_GroundTheory_Heights__Heights_Bridge_intNum_map_eq_geoNum_hyps_06c9c872cf2c (p : ℕ) [Fact p.Prime] (D : ℕ) :
    Geo.IsMultiProjPrime (RingHom.ker (red (ι := fun _ : Unit => Fin (D + 1)) p)) ∧
      (C (p : ℤ) : Geo.MRing (fun _ : Unit => Fin (D + 1))) ∈
        RingHom.ker (red (ι := fun _ : Unit => Fin (D + 1)) p) ∧
      ringKrullDim (Geo.MRing (fun _ : Unit => Fin (D + 1)) ⧸
          RingHom.ker (red (ι := fun _ : Unit => Fin (D + 1)) p)) =
        ((D + Fintype.card Unit : ℕ) : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Bridge».«intNum_map_eq_geoNum_hyps» := P2M_GroundTheory_Heights__Heights_Bridge_intNum_map_eq_geoNum_hyps_06c9c872cf2c
