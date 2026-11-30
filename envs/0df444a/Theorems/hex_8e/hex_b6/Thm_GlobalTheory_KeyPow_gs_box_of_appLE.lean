-- Prove2me | Theorems.hex_8e.hex_b6.Thm_GlobalTheory_KeyPow_gs_box_of_appLE
-- name    : GlobalTheory.KeyPow.gs_box_of_appLE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:19:31.88405+00:00
-- url     : https://prove2.me/theorems/8eb66b1f-96c9-53cd-869d-ca683c4ef29f
-- title:
--   Key Pow: gs box of app LE
-- statement:
--   The Key Pow construction uses the gs box of app LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsIsGrpPullbackPow.lean#L143-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsIsGrpPullbackPow.lean#L143-L154

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.KeyPow
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H] {j : ℕ}

theorem GlobalTheory.KeyPow.gs_box_of_appLE {X Y : Scheme.{0}} {J : Type} [Fintype J] {L : LB X} {M : LB Y} {p : J → (Y ⟶ X)}
    (a : LB.Iso M (LB.LinComb L p (fun _ => 1))) (s : L.Sec) (σ : M.Sec)
    (H : ∀ (jj : J → L.ι) (b : M.ι) (h : ∀ i, (LB.LinComb L p (fun _ => 1)).U jj ⊓ M.U b ≤ p i ⁻¹ᵁ L.U (jj i)),
      ∏ i, ((p i).appLE _ _ (h i)).hom (s.f (jj i)) =
        (show Γ(Y, (LB.LinComb L p (fun _ => 1)).U jj ⊓ M.U b) from (a.s (jj, b)).val) * resG _ inf_le_right (σ.f b))
    {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) (jj : J → L.ι) (b : M.ι) (h₁ : r z ∈ LB.wchart L p jj) (h₂ : r z ∈ M.U b) :
    ∏ i, gs (r ≫ p i) z _ (s.f (jj i)) = (gv a r z jj b).val * gs r z _ (σ.f b) := by sorry
