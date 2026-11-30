-- Prove2me | Theorems.hex_8f.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_VtMove_twist_of_val
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove.twist_of_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:39:49.038435+00:00
-- url     : https://prove2.me/theorems/8ff15348-d6fd-50a1-9693-ff26f010e800
-- title:
--   Vt Move: twist of val
-- statement:
--   The Vt Move construction uses the twist of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/VtMove.lean#L133-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/VtMove.lean#L133-L176

import Definitions.hex_0f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RegTie
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_e6.hex_cc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_MixEnd
import Definitions.hex_fd.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_VtMove
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove.twist_of_val {S₁ : Scheme.{0}} {A₁ : Over S₁} [GrpObj A₁] {M : LB A₁.left} (hM : M.IsLB) {T : Over S₁}
    {ψ : T ⊗ A₁ ⟶ T ⊗ A₁} {m : T ⊗ A₁ ⟶ A₁} {hm : ψ ≫ snd T A₁ = m} {a b : ℤ}
    {α : LB.Gen (LB.LinComb M (K := Fin 2) ![(snd T A₁).left, m.left] ![a, -b])} (hα : α.IsGen)
    {s : LB.Sec (LPow A₁ M b T)} {s' : LB.Sec (LPow A₁ M a T)}
    (h : ∀ (y : (T ⊗ A₁).left) (J : ((T ⊗ A₁).left ⟶ A₁.left) → M.ι), Good M y J →
      sval s' (𝟙 _) y J = (val α (𝟙 _) y J).val * sval s ψ.left y J) :
    IsTwistPull A₁ M ψ m hm a b α s s' := by sorry
