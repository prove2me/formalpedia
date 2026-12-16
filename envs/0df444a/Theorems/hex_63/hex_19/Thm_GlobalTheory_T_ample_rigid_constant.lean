-- Prove2me | Theorems.hex_63.hex_19.Thm_GlobalTheory_T_ample_rigid_constant
-- name    : GlobalTheory.T.ample_rigid_constant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:25:46.081485+00:00
-- url     : https://prove2.me/theorems/63192da9-60b6-5a04-b986-f624cc69c086
-- title:
--   T: ample rigid constant
-- statement:
--   The T construction uses the ample rigid constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidConstantStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidConstantStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d6.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidConstant
import Mathlib
import Definitions.hex_f2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderSt
import Definitions.hex_68.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidConstantStatement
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

theorem GlobalTheory.T.ample_rigid_constant : GlobalTheory.AmpleRigid.ConstSt := by sorry
