-- Prove2me | Theorems.hex_70.hex_53.Thm_ModelDimension_Near_fin_gen
-- name    : ModelDimension.Near.fin_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:52:40.345993+00:00
-- url     : https://prove2.me/theorems/7053b239-a6d3-4978-a8f2-1fe848d9deaa
-- title:
--   Near: fin gen
-- statement:
--   The Near construction uses the fin gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/DualMapRComp.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/DualMapRComp.lean#L54-L64

import Mathlib
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_61.hex_29.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_DualMapRComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)

theorem ModelDimension.Near.fin_gen {O A : Type} [CommRing O] [CommRing A] {α : O →+* A} (h : α.FiniteType) :
    ∃ s : Finset A, ∀ Q : Subring A, (∀ o, α o ∈ Q) → (∀ a ∈ s, a ∈ Q) → ∀ a, a ∈ Q := by sorry
