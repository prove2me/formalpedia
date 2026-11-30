-- Prove2me | Theorems.hex_62.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_VtMove_negT_snd__0b737e4aba7d
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_VtMove_negT_snd__0b737e4aba7d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:41:09.122205+00:00
-- url     : https://prove2.me/theorems/62715f5b-cbe9-503f-a834-bbebdba24510
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections Vt Move neg T snd  0b737e4aba7d: P2 M Reciprocity Theory Chart Restriction G Pullback Sections Vt Move neg T snd  0b737e4aba7d
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections Vt Move neg T snd  0b737e4aba7d construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections Vt Move neg T snd  0b737e4aba7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/VtMoveSym.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/VtMoveSym.lean#L37-L38

import Definitions.hex_fd.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_VtMove
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Definitions.hex_2b.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_VtMoveSym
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
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {T : Over S}

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_VtMove_negT_snd__0b737e4aba7d : (negT A T).left ≫ (snd T A).left = (snd T A ≫ (GrpObj.inv : A ⟶ A)).left := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«VtMove».«negT_snd'» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_VtMove_negT_snd__0b737e4aba7d
