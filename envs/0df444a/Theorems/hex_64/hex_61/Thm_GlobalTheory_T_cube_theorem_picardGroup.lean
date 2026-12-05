-- Prove2me | Theorems.hex_64.hex_61.Thm_GlobalTheory_T_cube_theorem_picardGroup
-- name    : GlobalTheory.T.cube_theorem_picardGroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:26:00.350051+00:00
-- url     : https://prove2.me/theorems/64619717-640a-55b7-b298-bd3d83c0734f
-- title:
--   T: cube theorem picard Group
-- statement:
--   The T construction uses the cube theorem picard Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeTheoremPicardGroupStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeTheoremPicardGroupStatement.lean#L9-L10

import Mathlib
import Definitions.hex_0f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeTheoremPicardGroup
import Mathlib
import Definitions.hex_0d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffOfSec
import Definitions.hex_ae.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeTheoremPicardGroupStatement
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cube_theorem_picardGroup : ∀ {S : Scheme.{0}} (B : Over S) [GrpObj B] [IsCommMonObj B] (M : GlobalTheory.UU.CP B) (x y z : B ⟶ B), GlobalTheory.CechPic.pull (x * y * z).left (GlobalTheory.CechPic.cls M.L.L M.L.isLB) + GlobalTheory.CechPic.pull x.left (GlobalTheory.CechPic.cls M.L.L M.L.isLB) + GlobalTheory.CechPic.pull y.left (GlobalTheory.CechPic.cls M.L.L M.L.isLB) + GlobalTheory.CechPic.pull z.left (GlobalTheory.CechPic.cls M.L.L M.L.isLB) = GlobalTheory.CechPic.pull (x * y).left (GlobalTheory.CechPic.cls M.L.L M.L.isLB) + GlobalTheory.CechPic.pull (x * z).left (GlobalTheory.CechPic.cls M.L.L M.L.isLB) + GlobalTheory.CechPic.pull (y * z).left (GlobalTheory.CechPic.cls M.L.L M.L.isLB) + GlobalTheory.CechPic.pull (1 : B ⟶ B).left (GlobalTheory.CechPic.cls M.L.L M.L.isLB) := by sorry
