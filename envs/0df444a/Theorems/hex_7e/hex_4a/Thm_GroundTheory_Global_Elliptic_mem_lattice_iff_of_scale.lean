-- Prove2me | Theorems.hex_7e.hex_4a.Thm_GroundTheory_Global_Elliptic_mem_lattice_iff_of_scale
-- name    : GroundTheory.Global.Elliptic.mem_lattice_iff_of_scale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:47.371043+00:00
-- url     : https://prove2.me/theorems/7e4a5b2e-8a14-5751-a78d-be6595267ce6
-- title:
--   Elliptic: mem lattice iff of scale
-- statement:
--   The Elliptic construction uses the mem lattice iff of scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformization.lean#L223-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformization.lean#L223-L230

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
variable {L L' : PeriodPair} {c : ℂ}

theorem GroundTheory.Global.Elliptic.mem_lattice_iff_of_scale (hc : c ≠ 0) (h : (L'.lattice : Set ℂ) = (c * ·) '' L.lattice)
    (z : ℂ) : c * z ∈ L'.lattice ↔ z ∈ L.lattice := by sorry
