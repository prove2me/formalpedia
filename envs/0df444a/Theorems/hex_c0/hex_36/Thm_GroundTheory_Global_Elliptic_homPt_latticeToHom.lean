-- Prove2me | Theorems.hex_c0.hex_36.Thm_GroundTheory_Global_Elliptic_homPt_latticeToHom
-- name    : GroundTheory.Global.Elliptic.homPt_latticeToHom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:46:39.995781+00:00
-- url     : https://prove2.me/theorems/c036a3e1-913d-53d3-823d-bf9bf15fa4b1
-- title:
--   Elliptic: hom Pt lattice To Hom
-- statement:
--   The Elliptic construction uses the hom Pt lattice To Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicConverse.lean#L138-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicConverse.lean#L138-L148

import Mathlib
import Definitions.hex_a8.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIsogeny
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Definitions.hex_13.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicConverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian KaehlerDifferential
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L₁ L₂ : PeriodPair}

theorem GroundTheory.Global.Elliptic.homPt_latticeToHom (α : latticeHom L₁ L₂) (z : ℂ) :
    homPt (latticeToHom α) (toPoint L₁ z) = toPoint L₂ (α * z) := by sorry
