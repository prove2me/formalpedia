-- Prove2me | Theorems.hex_54.hex_3f.Thm_UpperTheory_skew_unitary_reduction_theory
-- name    : UpperTheory.skew_unitary_reduction_theory
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:49:50.744736+00:00
-- url     : https://prove2.me/theorems/543fe4b0-2cc2-5d41-8770-85009dd72b18
-- title:
--   Upper Theory: skew unitary reduction theory
-- statement:
--   The Upper Theory construction uses the skew unitary reduction theory property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SkewUnitaryReductionTheory.lean#L55-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SkewUnitaryReductionTheory.lean#L55-L123

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_2f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelDomainReduction
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_0f.hex_64.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LeviRedDef
import Definitions.hex_1f.hex_3b.Def_Development_AutomorphicArithmetic_DivisorFrames_SkewUnitaryReductionTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf

theorem UpperTheory.skew_unitary_reduction_theory :
    GlobalTheory.Published.SiegelSetUnitary → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ) (W : Spc F E n) (r s : ℕ), B.IsGood σ → W.IsSkew σ B r s →
                 ∃ (q : ℕ) (x : Fin q → Fin n → E) (Cc : Set (UA σ W.J)) (C : ℝ) (A : ℕ), (∀ i, x i ≠ 0) ∧ IsCompact Cc ∧
                   ∀ g : UA σ W.J, ∃ γ ∈ ratU σ W.J, ∃ (τ : Fin q → (AE F E)ˣ) (a κ : UA σ W.J),
                     (∀ i, mat a *ᵥ incV F (x i) = (τ i).1 • incV F (x i)) ∧ κ ∈ Cc ∧ γ * g = a * κ ∧
                     (ht (γ * g) : ℝ) ≤ C * (∏ i, (1 + (absE F E (τ i) : ℝ))) ^ A := by sorry
