-- Prove2me | Theorems.hex_5d.hex_4a.Thm_P2M_UpperTheory_TNZ_ProductIrreducible__product_irreducible_of_distinct_twists_d1d368fb326d
-- name    : P2M_UpperTheory_TNZ_ProductIrreducible__product_irreducible_of_distinct_twists_d1d368fb326d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:13:56.322374+00:00
-- url     : https://prove2.me/theorems/5d4a54cc-37c6-5215-b1d2-2e7d088d1350
-- title:
--   P2 M Upper Theory TNZ Product Irreducible  product irreducible of distinct twists d1d368fb326d: P2 M Upper Theory TNZ Product Irreducible  product irreducible of distinct twists d1d368fb326d
-- statement:
--   The P2 M Upper Theory TNZ Product Irreducible  product irreducible of distinct twists d1d368fb326d construction uses the P2 M Upper Theory TNZ Product Irreducible  product irreducible of distinct twists d1d368fb326d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ProductIrreducible2.lean#L68-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ProductIrreducible2.lean#L68-L112

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_30.hex_a6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ProductIrreducible2
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.ProductIrreducible₂
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_UpperTheory_TNZ_ProductIrreducible__product_irreducible_of_distinct_twists_d1d368fb326d (hL : GlobalTheory.Mem.LiteralAutomorphy.LitLoc) :
    ∀ (s N : ℕ) (d : Fin s → ℕ) (hd : ∑ b, d b = N) (X : Fin s → Type) [∀ b, AddCommGroup (X b)]
      [∀ b, Module ℂ (X b)] (σ : ∀ b, Representation ℂ (GL (Fin (d b)) k) (X b)),
      (∀ b, IsSmooth (σ b)) → (∀ b, (σ b).IsIrreducible) → ∀ η : Fin s → kˣ →* ℂˣ,
      (∀ b c, b ≠ c → ∃ u : kˣ, valuation k (u : k) = 1 ∧ η b u ≠ η c u) →
      ∀ μ : ∀ b, Fin (d b) → kˣ →* ℂˣ,
      (∀ b j, IsSmoothChar (μ b j) ∧ ∀ u : kˣ, valuation k (u : k) = 1 → μ b j u = η b u) →
      (∀ b, IsCuspSupport (σ b) (fun _ => 1) (fun j => detRep (Fin 1) (μ b j))) →
        (multiProd (stdBlocks d hd) σ).IsIrreducible := by sorry

alias «UpperTheory».«TNZ».«ProductIrreducible₂».«product_irreducible_of_distinct_twists» := P2M_UpperTheory_TNZ_ProductIrreducible__product_irreducible_of_distinct_twists_d1d368fb326d
