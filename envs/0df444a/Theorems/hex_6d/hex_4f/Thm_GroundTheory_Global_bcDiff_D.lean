-- Prove2me | Theorems.hex_6d.hex_4f.Thm_GroundTheory_Global_bcDiff_D
-- name    : GroundTheory.Global.bcDiff_D
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:05.543661+00:00
-- url     : https://prove2.me/theorems/6d4f8f10-2daa-5327-965a-0a81395f6ddf
-- title:
--   Global: bc Diff D
-- statement:
--   The Global construction uses the bc Diff D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L166-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L166-L172

import Mathlib
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F']
variable (E : WeierstrassCurve F) [E.IsElliptic]
omit [E.IsElliptic]

theorem GroundTheory.Global.bcDiff_D (a : E.toAffine.FunctionField) :
    bcDiff (F' := F') E (D F _ a) = D F' _ (bcEmb (F' := F') E a) := by sorry
