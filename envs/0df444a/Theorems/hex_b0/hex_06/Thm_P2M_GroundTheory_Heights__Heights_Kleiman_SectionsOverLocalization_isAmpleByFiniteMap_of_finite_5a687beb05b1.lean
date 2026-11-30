-- Prove2me | Theorems.hex_b0.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAmpleByFiniteMap_of_finite_5a687beb05b1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAmpleByFiniteMap_of_finite_5a687beb05b1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:27.806917+00:00
-- url     : https://prove2.me/theorems/b006178c-fbaa-59d6-9e13-cabce84c927b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Ample By Finite Map of finite 5a687beb05b1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Ample By
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Ample By Finite Map of finite 5a687beb05b1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Ample By Finite Map of finite 5a687beb05b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L347-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L347-L355

import Mathlib
import Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_ae.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingFiniteSt
import Definitions.hex_03.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAmpleByFiniteMapOfFinite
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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAmpleByFiniteMap_of_finite_5a687beb05b1 (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) (D : Kleiman.AmpleData S x Q)
    (hfin : ∀ j, D.h j ≠ 0 → ∃ (r : ℕ) (b : Fin r → Ω),
      (∀ l, b l ∈ IndefiniteRowSideFullHecke.Kleiman2.preimRing S (graphVec x s) D.h j) ∧
        (IndefiniteRowSideFullHecke.Kleiman2.preimRing S (graphVec x s) D.h j : Set Ω) ⊆
          Submodule.span (Kleiman.ampleBase (S := S) D.h j) (Set.range b)) :
    IndefiniteRowSideFullHecke.Kleiman2.IsAmpleByFiniteMap S (graphVec x s) (graphDeg n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isAmpleByFiniteMap_of_finite» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAmpleByFiniteMap_of_finite_5a687beb05b1
