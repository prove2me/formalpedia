-- Prove2me | Theorems.hex_90.hex_31.Thm_GlobalTheory_ZH_CrdDown_val_of_rel
-- name    : GlobalTheory.ZH.CrdDown.val_of_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:27:50.702702+00:00
-- url     : https://prove2.me/theorems/9031c643-24f3-4772-9164-6015bfbf3a41
-- title:
--   Crd Down: val of rel
-- statement:
--   The Crd Down construction uses the val of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/HomogeneousCoordsOfIsValueAtFrame.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/HomogeneousCoordsOfIsValueAtFrame.lean#L15-L34

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_ee.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_HomogeneousCoordsOfIsValueAtFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CrdDown

theorem GlobalTheory.ZH.CrdDown.val_of_rel {K : Type} [CommRing K] {X Y : Scheme.{0}} (x : Sp K ⟶ X) (ρ : X ⟶ Y) (p : Sp K ⟶ Y)
    (hp : x ≫ ρ = p) (U : X.Opens) (V : Y.Opens) (W : (Sp K).Opens) (hU : ⊤ ≤ x ⁻¹ᵁ U) (hV : U ≤ ρ ⁻¹ᵁ V)
    (hW : ⊤ ≤ W) (hWV : W ≤ p ⁻¹ᵁ V) (u : Γ(Sp K, W)ˣ) :
    ∃ c : Kˣ, ∀ (f : Γ(Y, V)) (w : Γ(Sp K, ⊤)),
      ((Sp K).presheaf.map (homOfLE hWV).op).hom ((p.app V).hom f) =
        ((Sp K).presheaf.map (homOfLE le_top).op).hom w * u.val →
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom w = (c : K) * valR x U ((ρ.appLE V U hV).hom f) := by sorry
