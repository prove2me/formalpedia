-- Prove2me | Theorems.hex_ce.hex_98.Thm_GlobalTheory_T_ample_rigid_cube
-- name    : GlobalTheory.T.ample_rigid_cube
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:26:09.837025+00:00
-- url     : https://prove2.me/theorems/ce98b7cc-9277-53b5-996c-8d1e6bfe3c12
-- title:
--   T: ample rigid cube
-- statement:
--   The T construction uses the ample rigid cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidCubeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidCubeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidCube
import Mathlib
import Definitions.hex_f2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderSt
import Definitions.hex_5c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidCubeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AmpleRigid
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ample_rigid_cube : GlobalTheory.AmpleRigid.CubeSt := by sorry
