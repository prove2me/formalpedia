-- Prove2me | Theorems.hex_81.hex_0f.Thm_GroundTheory_Global_weberFunction_eq_iff
-- name    : GroundTheory.Global.weberFunction_eq_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T12:57:19.151448+00:00
-- url     : https://prove2.me/theorems/810fcf27-8e69-46db-bf23-8451cb0231ed
-- title:
--   Global: weber Function eq iff
-- statement:
--   The Global construction uses the weber Function eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/WeberFunctionAutomorphisms.lean#L203-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/WeberFunctionAutomorphisms.lean#L203-L233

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
variable [CharZero F] {W : WeierstrassCurve F} [W.IsElliptic]

theorem GroundTheory.Global.weberFunction_eq_iff [IsAlgClosed F] (hW : IsShortForm W) (P Q : W.toAffine.Point) :
    weberFunction W P = weberFunction W Q ↔
      ∃ ξ : MulAction.stabilizer (VariableChange F) W, automorphismPoint ξ P = Q := by sorry
