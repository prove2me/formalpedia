-- Prove2me | Theorems.hex_84.hex_4d.Thm_GlobalTheory_Vert_DivPull_val_detUnit_pull
-- name    : GlobalTheory.Vert.DivPull.val_detUnit_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:26:40.069918+00:00
-- url     : https://prove2.me/theorems/844d9864-6093-5b72-b2e2-c037959dddbe
-- title:
--   Div Pull: val det Unit pull
-- statement:
--   The Div Pull construction uses the val det Unit pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClsDivPullEqVPull.lean#L79-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClsDivPullEqVPull.lean#L79-L103

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_QCoh_pullbackSections_res
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections res_pullbackSections pullbackSections_res
  pullback_map_app_pullbackSections)
open GlobalTheory.Twist (resM resM_resM app_resM)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.DivPull
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z Z₁ : Model O}
  {f : Z₁.X ⟶ Z.X} (hf : f ≫ Z.str = Z₁.str) {E E' : Z.X.Modules} {r : ℕ}

theorem GlobalTheory.Vert.DivPull.val_detUnit_pull [E.IsQuasicoherent] [E'.IsQuasicoherent]
    [((Scheme.Modules.pullback f).obj E).IsQuasicoherent]
    [((Scheme.Modules.pullback f).obj E').IsQuasicoherent] [(Z.genRes.obj E).IsQuasicoherent]
    (φ : Z.GenIso E E') (c : Chart E r) (c' : Chart E' r) {V : Z.gen.toScheme.Opens}
    (hV : V ≤ Z.gen.ι ⁻¹ᵁ (c.U ⊓ c'.U)) {T : Z₁.gen.toScheme.Opens}
    (h : T ≤ Z₁.gen.ι ⁻¹ᵁ ((pullChart c f).U ⊓ (pullChart c' f).U))
    (hT : T ≤ GenIso.genMap hf ⁻¹ᵁ V) :
    ((φ.pull hf).detUnit (pullChart c f) (pullChart c' f) h).val =
      ((GenIso.genMap hf).appLE V T hT).hom (φ.detUnit c c' hV).val := by sorry
