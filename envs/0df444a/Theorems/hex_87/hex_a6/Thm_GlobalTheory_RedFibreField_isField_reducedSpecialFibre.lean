-- Prove2me | Theorems.hex_87.hex_a6.Thm_GlobalTheory_RedFibreField_isField_reducedSpecialFibre
-- name    : GlobalTheory.RedFibreField.isField_reducedSpecialFibre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:22:22.513007+00:00
-- url     : https://prove2.me/theorems/87a6fb54-dfa0-5bed-b7e5-b26ea9908ba1
-- title:
--   Red Fibre Field: is Field reduced Special Fibre
-- statement:
--   The Red Fibre Field construction uses the is Field reduced Special Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedSpecialFibreGlobalField.lean#L94-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedSpecialFibreGlobalField.lean#L94-L118

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedSpecialFibreGlobalField
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.RedFibreField

theorem GlobalTheory.RedFibreField.isField_reducedSpecialFibre : ∀ (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (Z : Scheme.{0}) (f : Z ⟶ Spec (.of O)), IsProper f →
    ConnectedSpace (specialFibre f) → IsField Γ(reducedSpecialFibre f, ⊤) := by sorry
