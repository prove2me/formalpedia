-- Prove2me | Theorems.hex_cc.hex_18.Thm_GlobalTheory_finsupp_vanishing_on_equiv_compl_prod
-- name    : GlobalTheory.finsupp_vanishing_on_equiv_compl_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:46.841157+00:00
-- url     : https://prove2.me/theorems/cc1870b3-5249-41de-b0be-e910d0b7ff02
-- title:
--   Global Theory: finsupp vanishing on equiv compl prod
-- statement:
--   The Global Theory construction uses the finsupp vanishing on equiv compl prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinsuppVanishingOnEquivComplProd.lean#L5-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinsuppVanishingOnEquivComplProd.lean#L5-L42

import Mathlib
import Definitions.hex_23.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsuppVanishingOnEquivComplProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.finsupp_vanishing_on_equiv_compl_prod :
    ∀ {I : Type} (S : Finset I) (n : ℕ),
    ∃ e : {l : I →₀ (Fin n → ℤ) // ∀ v ∈ S, l v = 0} ≃ ({i : I // i ∉ S} →₀ (Fin n → ℤ)),
      ∀ (M : Type) [CommMonoid M] (r : I → (Fin n → ℤ) → M), (∀ i, r i 0 = 1) →
        ∀ l, (e l).prod (fun i v => r i.1 v) = l.1.prod r := by sorry
