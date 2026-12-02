-- Prove2me | Theorems.hex_67.hex_44.Thm_GlobalTheory_EtC_FilteredElements_preservesFilteredColimits_iff_elements
-- name    : GlobalTheory.EtC.FilteredElements.preservesFilteredColimits_iff_elements
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:24:59.48364+00:00
-- url     : https://prove2.me/theorems/6744c9d8-2fa0-5276-9e10-04589fbfcc66
-- title:
--   Filtered Elements: preserves Filtered Colimits iff elements
-- statement:
--   The Filtered Elements construction uses the preserves Filtered Colimits iff elements property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreservesFilteredColimitsAddCommGrpIffElements.lean#L11-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreservesFilteredColimitsAddCommGrpIffElements.lean#L11-L52

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_96.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreservesFilteredColimitsAddCommGrpIffElements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FilteredElements

theorem GlobalTheory.EtC.FilteredElements.preservesFilteredColimits_iff_elements :
    ∀ (T : Type 1) [Category.{0} T] (N : T ⥤ AddCommGrpCat.{1}), PreservesFilteredColimitsOfSize.{0, 0} N ↔ ∀ (J : Type) [SmallCategory J] [IsFiltered J] (D : J ⥤ T) (c : Cocone D), IsColimit c → (∀ x : N.obj c.pt, ∃ j y, N.map (c.ι.app j) y = x) ∧ ∀ j (y : N.obj (D.obj j)), N.map (c.ι.app j) y = 0 → ∃ (k : J) (f : j ⟶ k), N.map (D.map f) y = 0 := by sorry
