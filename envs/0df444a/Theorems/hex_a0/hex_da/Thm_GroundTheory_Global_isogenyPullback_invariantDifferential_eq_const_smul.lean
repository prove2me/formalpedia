-- Prove2me | Theorems.hex_a0.hex_da.Thm_GroundTheory_Global_isogenyPullback_invariantDifferential_eq_const_smul
-- name    : GroundTheory.Global.isogenyPullback_invariantDifferential_eq_const_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:13.598795+00:00
-- url     : https://prove2.me/theorems/a0da4a4e-2353-5874-b600-1faa04fbed23
-- title:
--   Global: isogeny Pullback invariant Differential eq const smul
-- statement:
--   The Global construction uses the isogeny Pullback invariant Differential eq const smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialConstant.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialConstant.lean#L95-L97

import Mathlib
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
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
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]

theorem GroundTheory.Global.isogenyPullback_invariantDifferential_eq_const_smul (φ : Isogeny E E') :
    isogenyPullback φ (invariantDifferential E') = isogConst φ • invariantDifferential E := by sorry
