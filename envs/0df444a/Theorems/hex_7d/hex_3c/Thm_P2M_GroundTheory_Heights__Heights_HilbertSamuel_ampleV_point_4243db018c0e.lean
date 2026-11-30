-- Prove2me | Theorems.hex_7d.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_point_4243db018c0e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_point_4243db018c0e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:26:48.27263+00:00
-- url     : https://prove2.me/theorems/7d3cb8af-98ef-5087-a8e2-1f61822d221a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel ample V point 4243db018c0e: P2 M Ground Theory Heights  Heights Hilbert Samuel ample V point 4243db018c0e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel ample V point 4243db018c0e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel ample V point 4243db018c0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsLiftModel.lean#L38-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsLiftModel.lean#L38-L89

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_point_4243db018c0e (S : Type) [CommRing S] :
    KH.AmpleV S (⊥ : Ideal (MRingOver S PtIdx)) (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ampleV_point» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_point_4243db018c0e
