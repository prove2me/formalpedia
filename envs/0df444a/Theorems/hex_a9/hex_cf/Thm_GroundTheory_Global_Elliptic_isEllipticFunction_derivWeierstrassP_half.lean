-- Prove2me | Theorems.hex_a9.hex_cf.Thm_GroundTheory_Global_Elliptic_isEllipticFunction_derivWeierstrassP_half
-- name    : GroundTheory.Global.Elliptic.isEllipticFunction_derivWeierstrassP_half
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:45:21.248165+00:00
-- url     : https://prove2.me/theorems/a9cfc098-244c-5bce-a4fd-d256843cd322
-- title:
--   Elliptic: is Elliptic Function deriv Weierstrass P half
-- statement:
--   The Elliptic construction uses the is Elliptic Function deriv Weierstrass P half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L295-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L295-L297

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L : PeriodPair)

theorem GroundTheory.Global.Elliptic.isEllipticFunction_derivWeierstrassP_half : IsEllipticFunction L fun z ↦ ℘'[L] z / 2 := by sorry
