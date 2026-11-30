-- Prove2me | Theorems.hex_89.hex_c8.Thm_GlobalTheory_VerticalUnit_UnitAt_zpow
-- name    : GlobalTheory.VerticalUnit.UnitAt.zpow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:59:36.822607+00:00
-- url     : https://prove2.me/theorems/89c87c9d-71a9-56e5-a0b9-62ebd450fb7f
-- title:
--   Unit At: zpow
-- statement:
--   The Unit At construction uses the zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstMulUnitAtCodimOneOfFactorialBase.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstMulUnitAtCodimOneOfFactorialBase.lean#L13-L19

import Mathlib
import Definitions.hex_2f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqUnit
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibreGenericPointDvrOfPrimeStatement
import Definitions.hex_28.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeEqSpanOfCoheightLeOneStatement
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoheightOneNotMemOpenGenericPointStatement
import Definitions.hex_37.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulUnitAtCodimOneOfFactorialBase
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.VerticalUnit

theorem GlobalTheory.VerticalUnit.UnitAt.zpow {X : Scheme.{0}} [IsIntegral X] {x : X} {s : X.functionField} (hs : UnitAt x s) (n : ℤ) :
    UnitAt x (s ^ n) := by sorry
