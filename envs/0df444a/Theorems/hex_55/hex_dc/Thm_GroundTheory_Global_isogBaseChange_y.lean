-- Prove2me | Theorems.hex_55.hex_dc.Thm_GroundTheory_Global_isogBaseChange_y
-- name    : GroundTheory.Global.isogBaseChange_y
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:36:08.114128+00:00
-- url     : https://prove2.me/theorems/55dc9e77-b98f-580e-8063-3e51cd9caf57
-- title:
--   Global: isog Base Change y
-- statement:
--   The Global construction uses the isog Base Change y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeDescent.lean#L288-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeDescent.lean#L288-L292

import Mathlib
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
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
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F'] (E : WeierstrassCurve F)
  [E.IsElliptic]
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic] [DecidableEq F']

theorem GroundTheory.Global.isogBaseChange_y (φ : Isogeny E E') :
    (isogBaseChange (F' := F') φ).y = bcEmb (F' := F') E φ.y := by sorry
