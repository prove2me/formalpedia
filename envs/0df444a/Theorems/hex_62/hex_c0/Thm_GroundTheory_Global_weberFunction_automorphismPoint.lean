-- Prove2me | Theorems.hex_62.hex_c0.Thm_GroundTheory_Global_weberFunction_automorphismPoint
-- name    : GroundTheory.Global.weberFunction_automorphismPoint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T23:43:58.585854+00:00
-- url     : https://prove2.me/theorems/62c08390-92f0-4497-8a26-aa2d6c11bd07
-- title:
--   Global: weber Function automorphism Point
-- statement:
--   The Global construction uses the weber Function automorphism Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/WeberFunctionAutomorphisms.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/WeberFunctionAutomorphisms.lean#L122-L125

import Mathlib
import Definitions.hex_94.hex_4f.Def_GroundTheory_GlobalFields_ComplexMultiplication_WeberFunction
import Definitions.hex_2a.hex_42.Def_GroundTheory_GlobalFields_ComplexMultiplication_WeberFunctionAutomorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open WeierstrassCurve OnePoint ShortWeierstrass
variable {F : Type*} [Field F]
variable [CharZero F] {W : WeierstrassCurve F}
variable [W.IsElliptic]

theorem GroundTheory.Global.weberFunction_automorphismPoint (hW : IsShortForm W)
    (ξ : MulAction.stabilizer (VariableChange F) W) (P : W.toAffine.Point) :
    weberFunction W (automorphismPoint ξ P) = weberFunction W P := by sorry
