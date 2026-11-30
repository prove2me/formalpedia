-- Prove2me | Theorems.hex_5e.hex_ff.Thm_GroundTheory_Global_ffMap_algebraMap_eq_bcEmb
-- name    : GroundTheory.Global.ffMap_algebraMap_eq_bcEmb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:36:08.105474+00:00
-- url     : https://prove2.me/theorems/5effe10f-607b-573e-bb4d-b99e326b7b62
-- title:
--   Global: ff Map algebra Map eq bc Emb
-- statement:
--   The Global construction uses the ff Map algebra Map eq bc Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeDescent.lean#L267-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeDescent.lean#L267-L278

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

theorem GroundTheory.Global.ffMap_algebraMap_eq_bcEmb (f : E.toAffine.FunctionField) :
    ffMap (algebraMap F F') E f = bcEmb (F' := F') E f := by sorry
