-- Prove2me | Theorems.hex_95.hex_d4.Thm_GlobalTheory_ZH_SpanImm_closure_eq_top_iff
-- name    : GlobalTheory.ZH.SpanImm.closure_eq_top_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:33:39.654049+00:00
-- url     : https://prove2.me/theorems/95d40a62-4947-4309-b20a-33ccbf1fd3fd
-- title:
--   Span Imm: closure eq top iff
-- statement:
--   The Span Imm construction uses the closure eq top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsClosedImmersionBySectionsOfSpan.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsClosedImmersionBySectionsOfSpan.lean#L11-L29

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionBySectionsOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.SpanImm

theorem GlobalTheory.ZH.SpanImm.closure_eq_top_iff {A B J : Type} [CommRing A] [CommRing B] (c : A →+* B) (r : J → B) :
    Subring.closure (Set.range c ∪ Set.range r) = ⊤ ↔
      Function.Surjective (MvPolynomial.eval₂Hom c r) := by sorry
