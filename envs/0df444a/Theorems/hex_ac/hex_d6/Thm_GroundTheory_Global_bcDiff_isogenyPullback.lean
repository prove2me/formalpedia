-- Prove2me | Theorems.hex_ac.hex_d6.Thm_GroundTheory_Global_bcDiff_isogenyPullback
-- name    : GroundTheory.Global.bcDiff_isogenyPullback
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:24:59.963296+00:00
-- url     : https://prove2.me/theorems/acd696cc-87e8-5ed5-84ce-04012fb71b0e
-- title:
--   Global: bc Diff isogeny Pullback
-- statement:
--   The Global construction uses the bc Diff isogeny Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L220-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialBaseChange.lean#L220-L224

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
variable [E'.IsElliptic]

theorem GroundTheory.Global.bcDiff_isogenyPullback (φ : Isogeny E E') :
    bcDiff (F' := F') E (isogenyPullback φ (invariantDifferential E')) =
      isogenyPullback (isogBaseChange (F' := F') φ) (invariantDifferential (E'.baseChange F')) := by sorry
