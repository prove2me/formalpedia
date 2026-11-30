-- Prove2me | Theorems.hex_96.hex_e4.Thm_GlobalTheory_WpFam_exists_torsion_matrix
-- name    : GlobalTheory.WpFam.exists_torsion_matrix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:23:48.888926+00:00
-- url     : https://prove2.me/theorems/96e4846e-1f0d-5f48-a54e-399b285d5d26
-- title:
--   Wp Fam: exists torsion matrix
-- statement:
--   The Wp Fam construction uses the exists torsion matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionMatrixOfConjugateTransport.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionMatrixOfConjugateTransport.lean#L17-L23

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_4d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeQuotientCorrespondenceOfTorsionTransporStatement
import Definitions.hex_98.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveBijectiveRelationRowVecEqMatrixStatement
import Definitions.hex_4b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCorrespondenceTorsionRelationPropertiesStatement
import Definitions.hex_d7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMatrixOfConjugateTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open NumberField GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory.CMVal GlobalTheory.HeckeGal
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.WpFam

theorem GlobalTheory.WpFam.exists_torsion_matrix : ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (g : ℂ ≃+* ℂ) (t : (Af K)ˣ) (Λ₀ Λ₁ : PeriodPair) (Ω₀ Ω₁ : ℂ), TorsTransport ι g t Λ₀ Λ₁ Ω₀ Ω₁ → ∀ (c₀ c₁ : ℂ) (τ₀ τ₁ : ℍ), IsTauOf Λ₀ c₀ τ₀ → IsTauOf Λ₁ c₁ τ₁ → ∀ (N : ℕ) [NeZero N], ∃ A : GL (Fin 2) (ZMod N), ∀ x, ∃ k k' : K, ι k = c₀ * tors N τ₀ x ∧ ι k' = c₁ * tors N τ₁ (vmul x A) ∧ Tr t k k' := by sorry
