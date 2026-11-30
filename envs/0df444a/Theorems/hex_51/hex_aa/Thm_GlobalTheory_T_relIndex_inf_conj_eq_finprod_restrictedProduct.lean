-- Prove2me | Theorems.hex_51.hex_aa.Thm_GlobalTheory_T_relIndex_inf_conj_eq_finprod_restrictedProduct
-- name    : GlobalTheory.T.relIndex_inf_conj_eq_finprod_restrictedProduct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T20:56:31.992016+00:00
-- url     : https://prove2.me/theorems/51aa9d22-5ab4-4c07-8ab5-cfc5cb9fc580
-- title:
--   T: rel Index inf conj eq finprod restricted Product
-- statement:
--   The T construction uses the rel Index inf conj eq finprod restricted Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexInfConjEqFinprodRestrictedProductStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexInfConjEqFinprodRestrictedProductStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexInfConjEqFinprodRestrictedProduct
import Mathlib
import Definitions.hex_de.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexInfConjEqFinprodRestrictedProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relIndex_inf_conj_eq_finprod_restrictedProduct : ∀ (ι G : Type) [Group G] (H : ι → Type) [∀ i, Group (H i)] (p : ∀ i, G →* H i) (K T C : Subgroup G) (KH TH CH : ∀ i, Subgroup (H i)) (g : G), (∀ y : ∀ i, H i, (∀ᶠ i in cofinite, y i ∈ KH i) → ∃ x : G, ∀ i, p i x = y i) → (∀ x : G, ∀ᶠ i in cofinite, p i x ∈ KH i) → (∀ x : G, x ∈ K ↔ ∀ i, p i x ∈ KH i) → (∀ x, x ∈ T ↔ ∀ i, p i x ∈ TH i) → (∀ x, x ∈ C ↔ x ∈ T ∧ ∀ i, p i x ∈ CH i) → (∀ i, CH i ≤ TH i) → (∀ i, TH i ⊓ (KH i).map (MulAut.conj (p i g)).toMonoidHom ≤ CH i ∧ (TH i ⊓ (KH i).map (MulAut.conj (p i g)).toMonoidHom).relIndex (CH i) ≠ 0) → (∀ᶠ i in cofinite, CH i ≤ KH i) → (T ⊓ K.map (MulAut.conj g).toMonoidHom).relIndex C = ∏ᶠ i, (TH i ⊓ (KH i).map (MulAut.conj (p i g)).toMonoidHom).relIndex (CH i) := by sorry
