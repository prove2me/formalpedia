-- Prove2me | Theorems.hex_77.hex_ff.Thm_GlobalTheory_ThetaGerm_associated_gs_down
-- name    : GlobalTheory.ThetaGerm.associated_gs_down
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:00:26.673553+00:00
-- url     : https://prove2.me/theorems/77ffe69c-0491-5131-84bc-9c9a68ca9c69
-- title:
--   Theta Germ: associated gs down
-- statement:
--   The Theta Germ construction uses the associated gs down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ThetaFamilyOriginGermOfMultiplication.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ThetaFamilyOriginGermOfMultiplication.lean#L17-L27

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_aa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaFamilyOriginGermOfMultiplication
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaGerm

theorem GlobalTheory.ThetaGerm.associated_gs_down {X Y Z : Scheme.{0}} (L : LB X) (σ : Y ⟶ X) (ρ : X ⟶ Y) (e : ρ ≫ σ = 𝟙 X) (n : ℤ)
    (b : (LB.LinComb L (K := Fin 1) (fun _ => σ) (fun _ => n)).Sec) (r : Z ⟶ X) (z : Z) (j : PUnit → L.ι)
    (hj : r z ∈ LB.wchart L (fun _ : PUnit => 𝟙 X) j) {J : (Z ⟶ X) → L.ι} (hJ : Good L z J) :
    Associated (gs r z (LB.wchart L (fun _ : PUnit => 𝟙 X) j) ((PowSec.down L σ ρ e n b).f j))
      (sval b (r ≫ ρ) z J) := by sorry
