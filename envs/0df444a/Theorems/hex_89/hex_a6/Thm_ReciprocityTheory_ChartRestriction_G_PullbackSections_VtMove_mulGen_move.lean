-- Prove2me | Theorems.hex_89.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_VtMove_mulGen_move
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove.mulGen_move
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:07:15.283729+00:00
-- url     : https://prove2.me/theorems/89a67f24-7e8c-5e0a-b581-c23d4e042feb
-- title:
--   Vt Move: mul Gen move
-- statement:
--   The Vt Move construction uses the mul Gen move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/VtMove.lean#L246-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/VtMove.lean#L246-L289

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
open ReciprocityTheory.ChartRestriction.G.PullbackSections.MixEnd

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove.mulGen_move {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {H : Host E} {S₂ S₂' : Scheme.{0}}
    {t' : SAB H S₂'} {t : SAB H S₂} {f₂ : S₂' ⟶ S₂} (m : SABMap t' t f₂)
    (w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)) (hw : RigIso m w) (N : ℕ)
    (α₀ : LB.Gen (LB.LinComb t.PP.L (K := Fin 2) ![𝟙 t.G.left, (mulA t.G N).left] ![(N : ℤ) ^ 2, -1]))
    (hα : α₀.IsGen) (hN : IsNormMul t.G t.PP.L t.PP.rig N α₀) :
    ∃ α₀' : LB.Gen (LB.LinComb t'.PP.L (K := Fin 2) ![𝟙 t'.G.left, (mulA t'.G N).left] ![(N : ℤ) ^ 2, -1]),
      α₀'.IsGen ∧
      PMaps w ![𝟙 t'.G.left, (mulA t'.G N).left] ![𝟙 t.G.left, (mulA t.G N).left] ![(N : ℤ) ^ 2, -1] α₀' α₀ m.φ ∧
      IsNormMul t'.G t'.PP.L t'.PP.rig N α₀' := by sorry
