-- Prove2me | Theorems.hex_9c.hex_14.Thm_DiscreteGroups_sglob_LConvKir_sum_char_eq_zero
-- name    : DiscreteGroups.sglob.LConvKir.sum_char_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:46:26.762598+00:00
-- url     : https://prove2.me/theorems/9c14c741-4e0b-54e0-86cc-08500503dd83
-- title:
--   LConv Kir: sum char eq zero
-- statement:
--   The LConv Kir construction uses the sum char eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvKirC.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvKirC.lean#L12-L30

import Mathlib
import Definitions.hex_0b.hex_d3.Def_Development_DiscreteGroups_GlobalIrreducibility_ContinuousKinv2
import Definitions.hex_3e.hex_13.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.PRep
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKir

theorem DiscreteGroups.sglob.LConvKir.sum_char_eq_zero {A : Type} [AddCommGroup A] (L L'' : AddSubgroup A)
    [Fintype (L ⧸ L''.addSubgroupOf L)] (χ : A → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y)
    (h'' : ∀ x ∈ L'', χ x = 1) (x₀ : L) (hne : χ x₀ ≠ 1) :
    ∑ q : L ⧸ L''.addSubgroupOf L, χ ((Quotient.out q : L) : A) = 0 := by sorry
