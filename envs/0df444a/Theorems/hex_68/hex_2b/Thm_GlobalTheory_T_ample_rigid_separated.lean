-- Prove2me | Theorems.hex_68.hex_2b.Thm_GlobalTheory_T_ample_rigid_separated
-- name    : GlobalTheory.T.ample_rigid_separated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:23:43.937605+00:00
-- url     : https://prove2.me/theorems/682b9c4f-8245-56c8-9185-def93d5fdf0a
-- title:
--   T: ample rigid separated
-- statement:
--   The T construction uses the ample rigid separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidSeparatedStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidSeparatedStatement.lean#L9-L10

import Mathlib
import Definitions.hex_80.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidSeparated
import Mathlib
import Definitions.hex_f2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderSt
import Definitions.hex_01.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidSeparatedStatement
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

theorem GlobalTheory.T.ample_rigid_separated : GlobalTheory.AmpleRigid.ConstSt → GlobalTheory.AmpleRigid.CubeSt → GlobalTheory.AmpleRigid.SeparatedSt := by sorry
