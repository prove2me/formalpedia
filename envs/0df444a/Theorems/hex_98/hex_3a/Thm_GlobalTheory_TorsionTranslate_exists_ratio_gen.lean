-- Prove2me | Theorems.hex_98.hex_3a.Thm_GlobalTheory_TorsionTranslate_exists_ratio_gen
-- name    : GlobalTheory.TorsionTranslate.exists_ratio_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:42:46.790645+00:00
-- url     : https://prove2.me/theorems/983adf5d-ba80-5c8b-bf9e-ec180988ae47
-- title:
--   Torsion Translate: exists ratio gen
-- statement:
--   The Torsion Translate construction uses the exists ratio gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExpandsAtTranslateTorsion.lean#L86-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExpandsAtTranslateTorsion.lean#L86-L131

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_e3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsion
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionTranslate
open ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.TorsionTranslate.exists_ratio_gen {S T E B G : Scheme.{0}} {M : LB B} {L : LB G} {F : E ⟶ B} {F' : E ⟶ G}
    (w : LB.Iso (L.pull F') (M.pull F)) (hw : w.IsGen) {K : Type} [Fintype K] {ε : K → ℤ} (φ : K → (S ⟶ B))
    (φ' : K → (S ⟶ G)) (θ : T ⟶ S) (p : K → (T ⟶ E)) (hp : ∀ k, p k ≫ F = θ ≫ φ k) (hp' : ∀ k, p k ≫ F' = θ ≫ φ' k)
    (t : LB.Gen (LB.LinComb M φ ε)) (ht : t.IsGen) (t' : LB.Gen (LB.LinComb L φ' ε)) (ht' : t'.IsGen)
    (j₀ : K → M.ι) (h₀ : LB.wchart M φ j₀ = ⊤) (j₀' : K → L.ι) (h₀' : LB.wchart L φ' j₀' = ⊤) :
    ∃ ρ : Γ(T, ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ T) (z : Z) (j : K → M.ι) (j' : K → L.ι),
      (r ≫ θ) z ∈ LB.wchart M φ j → (r ≫ θ) z ∈ LB.wchart L φ' j' →
      gm r z ⊤ ρ * gm (r ≫ θ) z (LB.wchart M φ j) (t.s j) =
        gm (r ≫ θ) z (LB.wchart L φ' j') (t'.s j') * ∏ k, gw w (r ≫ p k) z (j k) (fun _ => j' k) ^ ε k := by sorry
