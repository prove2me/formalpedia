-- Prove2me | Theorems.hex_78.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_chartRes_surjective_353a2beed5a9
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_chartRes_surjective_353a2beed5a9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:07:16.137659+00:00
-- url     : https://prove2.me/theorems/7884de76-2019-46b9-8866-552d472f8699
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Restriction Points chart Res surjective 353a2beed5a9: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Rest
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Restriction Points chart Res surjective 353a2beed5a9 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Restriction Points chart Res surjective 353a2beed5a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionPoints.lean#L146-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionPoints.lean#L146-L155

import Mathlib
import Definitions.hex_43.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfParts
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_b1.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionPoints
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts modVec resImage residue ResField)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RestrictionPoints
variable {S : Type*} [CommRing S] {Ω : Type*} [Field Ω] [Algebra S Ω] {K : Type} {ι : K → Type}
variable (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime]
variable (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
include hc

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_chartRes_surjective_353a2beed5a9 (c₁ : ∀ k, ι k) (hv : ∀ k, modVec S y c p ⟨k, c₁ k⟩ ≠ 0) :
    Function.Surjective (chartRes y c p hc c₁ hv) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RestrictionPoints».«chartRes_surjective» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_chartRes_surjective_353a2beed5a9
