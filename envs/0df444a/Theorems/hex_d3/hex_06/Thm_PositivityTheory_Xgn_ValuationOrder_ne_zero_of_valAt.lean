-- Prove2me | Theorems.hex_d3.hex_06.Thm_PositivityTheory_Xgn_ValuationOrder_ne_zero_of_valAt
-- name    : PositivityTheory.Xgn.ValuationOrder.ne_zero_of_valAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:43:45.509778+00:00
-- url     : https://prove2.me/theorems/d306e3c5-ff4f-5d51-bc72-8e9bd817a5dd
-- title:
--   Valuation Order: ne zero of val At
-- statement:
--   The Valuation Order construction uses the ne zero of val At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValuationAtCentreOrder.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValuationAtCentreOrder.lean#L64-L67

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_46.hex_28.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValuationAtCentreOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ValuationOrder
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}

theorem PositivityTheory.Xgn.ValuationOrder.ne_zero_of_valAt {a : Ω} {r : R} (h : ValAt ξ z a r) (hr : IsUnit r) : a ≠ 0 := by sorry
