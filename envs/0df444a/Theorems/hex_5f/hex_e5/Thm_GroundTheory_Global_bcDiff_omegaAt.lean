-- Prove2me | Theorems.hex_5f.hex_e5.Thm_GroundTheory_Global_bcDiff_omegaAt
-- name    : GroundTheory.Global.bcDiff_omegaAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:50:14.848828+00:00
-- url     : https://prove2.me/theorems/5fe52167-1b5d-5778-b87c-7b9b6cfb23a0
-- title:
--   Global: bc Diff omega At
-- statement:
--   The Global construction uses the bc Diff omega At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L189-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L189-L209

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
variable [DecidableEq F'] {E} {E' : WeierstrassCurve F}
omit [E.IsElliptic] [DecidableEq F']

theorem GroundTheory.Global.bcDiff_omegaAt (P : (E'.baseChange E.toAffine.FunctionField).toAffine.Point) :
    bcDiff (F' := F') E (omegaAt E' P) =
      omegaAt (E'.baseChange F') (Point.map (W' := E') (bcEmb (F' := F') E) P :
        ((E'.baseChange F').baseChange (E.baseChange F').toAffine.FunctionField).toAffine.Point) := by sorry
