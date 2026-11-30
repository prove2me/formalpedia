-- Prove2me | Theorems.hex_8f.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pow_sub_iff_graph_3c139aa34853
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pow_sub_iff_graph_3c139aa34853
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:39:50.610421+00:00
-- url     : https://prove2.me/theorems/8f7be5e5-a5ee-5a79-afc0-524ae84f5bca
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem pow sub iff graph 3c139aa34853: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem pow sub iff graph
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem pow sub iff graph 3c139aa34853 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem pow sub iff graph 3c139aa34853 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L159-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L159-L198

import Mathlib
import Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_ae.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingFiniteSt
import Definitions.hex_03.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAmpleByFiniteMapOfFinite
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pow_sub_iff_graph_3c139aa34853 (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω) (hgen : IsGraphGen Q n s)
    {i : Fin (N + 1)} (hi : x i ≠ 0) (k : ℕ) (t : Ω) :
    t ∈ (Q.pow k).sub (Kleiman.singleChart hi) ↔
      ∀ j, s j ≠ 0 → t * (x i ^ n * (s j)⁻¹) ^ k ∈ graphRing S x s i j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_pow_sub_iff_graph» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pow_sub_iff_graph_3c139aa34853
