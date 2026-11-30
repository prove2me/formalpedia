-- Prove2me | Theorems.hex_6a.hex_bd.Thm_GroundTheory_Global_isogConst_mulIsogeny
-- name    : GroundTheory.Global.isogConst_mulIsogeny
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:12.540313+00:00
-- url     : https://prove2.me/theorems/6abd0f6c-5eff-5d23-8ab5-2ca132859ba0
-- title:
--   Global: isog Const mul Isogeny
-- statement:
--   The Global construction uses the isog Const mul Isogeny property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialConstant.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialConstant.lean#L106-L108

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
variable (E)

theorem GroundTheory.Global.isogConst_mulIsogeny (n : ℤ) (hn : n ≠ 0) : isogConst (mulIsogeny E n hn) = n := by sorry
