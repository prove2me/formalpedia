-- Prove2me | Theorems.hex_7c.hex_3c.Thm_GlobalTheory_T_exists_equiv_finsupp_compl_prod_eq
-- name    : GlobalTheory.T.exists_equiv_finsupp_compl_prod_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:19:11.90428+00:00
-- url     : https://prove2.me/theorems/7c3c6375-fa25-4b5e-a8e4-653123c8667f
-- title:
--   T: exists equiv finsupp compl prod eq
-- statement:
--   The T construction uses the exists equiv finsupp compl prod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinsuppVanishingOnEquivComplProdStatement.lean#L5-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinsuppVanishingOnEquivComplProdStatement.lean#L5-L9

import Mathlib
import Definitions.hex_23.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsuppVanishingOnEquivComplProd
import Mathlib
import Definitions.hex_56.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsuppVanishingOnEquivComplProdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_equiv_finsupp_compl_prod_eq : ∀ {I : Type} (S : Finset I) (n : ℕ),
    ∃ e : {l : I →₀ (Fin n → ℤ) // ∀ v ∈ S, l v = 0} ≃ ({i : I // i ∉ S} →₀ (Fin n → ℤ)),
      ∀ (M : Type) [CommMonoid M] (r : I → (Fin n → ℤ) → M), (∀ i, r i 0 = 1) →
        ∀ l, (e l).prod (fun i v => r i.1 v) = l.1.prod r := by sorry
