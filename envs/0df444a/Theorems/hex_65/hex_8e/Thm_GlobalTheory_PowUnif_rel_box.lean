-- Prove2me | Theorems.hex_65.hex_8e.Thm_GlobalTheory_PowUnif_rel_box
-- name    : GlobalTheory.PowUnif.rel_box
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:55:48.929982+00:00
-- url     : https://prove2.me/theorems/658e7bcf-3fcc-566d-82a9-7a117ffb32f0
-- title:
--   Pow Unif: rel box
-- statement:
--   The Pow Unif construction uses the rel box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ChangeChart.lean#L135-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ChangeChart.lean#L135-L188

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_3f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BoxSymIsSymmetry
import Definitions.hex_35.hex_63.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ChangeChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PowUnif
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily GlobalTheory.UnifPullRig
variable {B B' G G' T T' T₁ T₁' : Scheme.{0}} {M : LB B} {M' : LB B'} {L : LB G} {j : ℕ}
  {pr : Fin j → (B' ⟶ B)} {prG : Fin j → (G' ⟶ G)} {p : T ⟶ B} {p' : T' ⟶ B'} {f : T ⟶ G} {f' : T' ⟶ G'}

theorem GlobalTheory.PowUnif.rel_box (hM : M.IsLB) (hM' : M'.IsLB) (hL : L.IsLB)
    {w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))} {we : LB.Iso (L.pull f) (M.pull p)}
    {we' : LB.Iso ((LB.LinComb L prG (fun _ => 1)).pull f') (M'.pull p')} {h : Fin j → (T' ⟶ T)}
    (hwe : we.IsGen) (Q : BoxSquare w we we' h)
    (hF : ∀ i, h i ≫ f = f' ≫ prG i) (hE : ∀ i, p' ≫ pr i = h i ≫ p)
    {K : Type} [Fintype K] {ε : K → ℤ} {Z YL YM YM' : Scheme.{0}} (z : Z) (P : K → (Z ⟶ T'))
    {φ : K → (YL ⟶ G)} {ψ : K → (YM ⟶ B)} {ψ' : K → (YM' ⟶ B')}
    {tL : LB.Gen (LB.LinComb L φ ε)} (htL : tL.IsGen) (tM : LB.Gen (LB.LinComb M ψ ε))
    (tM' : LB.Gen (LB.LinComb M' ψ' ε)) (mB : Z ⟶ YM') (nB : Fin j → (Z ⟶ YM)) (nG : Fin j → (Z ⟶ YL))
    (c₁ : ∀ i k, (P k ≫ h i) ≫ f = nG i ≫ φ k) (c₂ : ∀ k, P k ≫ p' = mB ≫ ψ' k)
    (c₃ : ∀ i k, (P k ≫ h i) ≫ p = nB i ≫ ψ k)
    (HM : ∀ J J', Good M z J → Good M' z J' →
      (∏ k, om w z J J' (mB ≫ ψ' k) ^ ε k) * val tM' mB z J' = ∏ i, val tM (nB i) z J)
    (HU : ∀ i J N, Good M z J → Good L z N → val tM (nB i) z J =
      (∏ k, Geo.Tor.gw we (P k ≫ h i) z (J (nB i ≫ ψ k)) (fun _ => N (nG i ≫ φ k)) ^ ε k) * val tL (nG i) z N)
    (jL : K → Fin j → L.ι) (jM' : K → M'.ι) (coh : LB.Coh M' (fun k => mB ≫ ψ' k) jM')
    (mM : ∀ k, ψ' k (mB z) ∈ M'.U (jM' k)) (mL : ∀ k i, φ k (nG i z) ∈ L.U (jL k i)) :
    gm mB z (LB.wchart M' ψ' jM') (tM'.s jM') =
      (∏ k, Geo.Tor.gw we' (P k) z (jM' k) (fun _ => jL k) ^ ε k) *
        ∏ i, gm (nG i) z (LB.wchart L φ (fun k => jL k i)) (tL.s (fun k => jL k i)) := by sorry
