-- Prove2me | Theorems.hex_82.hex_ce.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_VtMove_hom_ext__7050af748b0f
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_VtMove_hom_ext__7050af748b0f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:39:55.776361+00:00
-- url     : https://prove2.me/theorems/82ce3cb0-4abb-5a15-bcc3-c5ead09cc852
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections Vt Move hom ext  7050af748b0f: P2 M Reciprocity Theory Chart Restriction G Pullback Sections Vt Move hom ext  7050af748b0f
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections Vt Move hom ext  7050af748b0f construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections Vt Move hom ext  7050af748b0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/VtMove.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/VtMove.lean#L46-L47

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

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_VtMove_hom_ext__7050af748b0f {Y : Scheme.{0}} {a b : Y ⟶ (T₀ ⊗ G).left} (h1 : a ≫ (fst T₀ G).left = b ≫ (fst T₀ G).left)
    (h2 : a ≫ (snd T₀ G).left = b ≫ (snd T₀ G).left) : a = b := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«VtMove».«hom_ext₀» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_VtMove_hom_ext__7050af748b0f
