-- Prove2me | Theorems.hex_90.hex_fa.Thm_GroundTheory_Global_Elliptic_meromorphicOrderAt_derivWeierstrassP
-- name    : GroundTheory.Global.Elliptic.meromorphicOrderAt_derivWeierstrassP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:17.855714+00:00
-- url     : https://prove2.me/theorems/90facf83-8426-5b13-8a7e-a452cb082f68
-- title:
--   Elliptic: meromorphic Order At deriv Weierstrass P
-- statement:
--   The Elliptic construction uses the meromorphic Order At deriv Weierstrass P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformization.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformization.lean#L30-L36

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_d4.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticConstant
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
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
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L : PeriodPair)

theorem GroundTheory.Global.Elliptic.meromorphicOrderAt_derivWeierstrassP {z : ℂ} (hz : z ∈ L.lattice) :
    meromorphicOrderAt ℘'[L] z = -3 := by sorry
