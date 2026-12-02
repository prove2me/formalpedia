-- Prove2me | Theorems.hex_5d.hex_3f.Thm_GlobalTheory_WpFam_Transp_main
-- name    : GlobalTheory.WpFam.Transp.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:14:15.338967+00:00
-- url     : https://prove2.me/theorems/5d3f63b3-e2bd-5ae9-9152-9c571f8861c8
-- title:
--   Transp: main
-- statement:
--   The Transp construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinWeierstrassTorsionConjTransport.lean#L20-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinWeierstrassTorsionConjTransport.lean#L20-L49

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_eb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEisensteinDivPeriod
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularGroupRowVecAndConjRightActions
import Definitions.hex_b7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOfLatticeTauLatticeMembership
import Definitions.hex_2e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneityOfIsTauOfStatement
import Definitions.hex_cd.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinWeierstrassValuesLatticeTauStatement
import Definitions.hex_9b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransportSecondEisensteinCmStatement
import Definitions.hex_4a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMatrixOfConjugateTransportStatement
import Definitions.hex_04.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinWeierstrassTorsionConjTransport
import Theorems.hex_24.hex_ef.Thm_GlobalTheory_LatOfMult_main
import Theorems.hex_aa.hex_ac.Thm_GlobalTheory_NormSqOfSquareEqNeg_main
import Theorems.hex_0b.hex_9c.Thm_GlobalTheory_RelLin_main
import Theorems.hex_5b.hex_20.Thm_GlobalTheory_RelTors_main
import Theorems.hex_7f.hex_c1.Thm_GlobalTheory_WpFam_LatConst_main
import Theorems.hex_72.hex_a2.Thm_GlobalTheory_WpFam_TauVal_main
import Theorems.hex_4a.hex_87.Thm_GlobalTheory_WpFam_TorsMem_main
import Theorems.hex_2b.hex_f7.Thm_GlobalTheory_WpFam_TrAdd_main
import Theorems.hex_8d.hex_f2.Thm_GlobalTheory_WpFam_TrIs_main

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
open GlobalTheory GlobalTheory.WpFam GlobalTheory.WpFam.Transp

theorem GlobalTheory.WpFam.Transp.main : ∀ (K : Type) [Field K] [NumberField K] (d : ℕ) (δ : K) (ι : K →+* ℂ) (g : ℂ ≃+* ℂ) (t : (Af K)ˣ) (Λ₀ Λ₁ : PeriodPair) (Ω₀ Ω₁ : ℂ), 0 < d → δ ^ 2 = -(d : K) → TorsTransport ι g t Λ₀ Λ₁ Ω₀ Ω₁ → ∀ (c₀ c₁ : ℂ) (τ₀ τ₁ : ℍ), IsTauOf Λ₀ c₀ τ₀ → IsTauOf Λ₁ c₁ τ₁ → ∀ ω₀ ω₁ : ℂ, ω₀ = Ω₀ * c₀ / (2 * Real.pi * Complex.I) → ω₁ = Ω₁ * c₁ / (2 * Real.pi * Complex.I) → ω₀ ≠ 0 ∧ ω₁ ≠ 0 ∧ g (E₄ τ₀ / ω₀ ^ 4) = E₄ τ₁ / ω₁ ^ 4 ∧ g (E₆ τ₀ / ω₀ ^ 6) = E₆ τ₁ / ω₁ ^ 6 ∧ g (G2s τ₀ / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 / ω₀ ^ 2) = G2s τ₁ / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 / ω₁ ^ 2 ∧ ∀ (N : ℕ) [NeZero N], ∃ A : GL (Fin 2) (ZMod N), (∀ x, ∃ k k' : K, ι k = c₀ * tors N τ₀ x ∧ ι k' = c₁ * tors N τ₁ (vmul x A) ∧ Tr t k k') ∧ ∀ x, g (wp N x τ₀ / ω₀ ^ 2) = wp N (vmul x A) τ₁ / ω₁ ^ 2 ∧ g (wpd N x τ₀ / ω₀ ^ 3) = wpd N (vmul x A) τ₁ / ω₁ ^ 3 := by sorry
