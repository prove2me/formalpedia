-- Prove2me | Theorems.hex_57.hex_5d.Thm_GlobalTheory_WittLineCT_isConstTerm_zero_of_isConstTerm_zero
-- name    : GlobalTheory.WittLineCT.isConstTerm_zero_of_isConstTerm_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:36:05.211126+00:00
-- url     : https://prove2.me/theorems/575d05bd-1b57-5598-af1e-e976efe33198
-- title:
--   Witt Line CT: is Const Term zero of is Const Term zero
-- statement:
--   The Witt Line CT construction uses the is Const Term zero of is Const Term zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIsotropicVectors.lean#L69-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIsotropicVectors.lean#L69-L102

import Mathlib
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMovesIsotropicLineToScalarStatement
import Definitions.hex_08.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorNonzeroPairingsStatement
import Definitions.hex_96.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalConjugateUnipotentRadicalStatement
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIsotropicVectors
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.WittLineCT

theorem GlobalTheory.WittLineCT.isConstTerm_zero_of_isConstTerm_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ φ : GAd σ J → ℂ, (∀ γ ∈ ratPts σ J, ∀ g, φ (γ * g) = φ g) →
      ∀ x₀ x : Matrix (Fin n) (Fin 1) E, x₀ ≠ 0 → Formalism.UG.cT (σ : E →+* E) x₀ * J * x₀ = 0 → x ≠ 0 →
        Formalism.UG.cT (σ : E →+* E) x * J * x = 0 → IsConstTerm σ J x₀ φ 0 → IsConstTerm σ J x φ 0 := by sorry
