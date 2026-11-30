-- Prove2me | Theorems.hex_76.hex_37.Thm_GlobalTheory_exists_finiteDimensional_intermediateField_eq_range_fractionRing
-- name    : GlobalTheory.exists_finiteDimensional_intermediateField_eq_range_fractionRing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:25:43.114434+00:00
-- url     : https://prove2.me/theorems/7637a005-7517-4849-b1cc-f7fd21846b9c
-- title:
--   Global Theory: exists finite Dimensional intermediate Field eq range fraction Ring
-- statement:
--   The Global Theory construction uses the exists finite Dimensional intermediate Field eq range fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImageFiniteExtension.lean#L5-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImageFiniteExtension.lean#L5-L48

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImageFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_finiteDimensional_intermediateField_eq_range_fractionRing
    (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O]
    [Module.Finite ℤ_[l] O] (ι : FractionRing O →+* PadicAlgCl l)
    (hι : ∀ z : ℤ_[l], ι (algebraMap O (FractionRing O) (algebraMap ℤ_[l] O z)) =
      algebraMap ℚ_[l] (PadicAlgCl l) (z : ℚ_[l])) :
    ∃ L : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] L ∧
      ∀ y, y ∈ L ↔ ∃ a, ι a = y := by sorry
