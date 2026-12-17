-- Prove2me | Theorems.hex_5a.hex_5f.Thm_UpperTheory_local_theta_functional
-- name    : UpperTheory.local_theta_functional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:29:23.618985+00:00
-- url     : https://prove2.me/theorems/5a5fb617-7e39-59e6-b2ca-76ffe7f06c2f
-- title:
--   Upper Theory: local theta functional
-- statement:
--   The Upper Theory construction uses the local theta functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalThetaFunctional.lean#L69-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalThetaFunctional.lean#L69-L133

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorIsotropicTranslationCharSplitStatement
import Definitions.hex_69.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterAndTranslationCoordsSurjectivStatement
import Definitions.hex_4d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelUnitaryConjugate
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Definitions.hex_77.hex_75.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalThetaFunctional
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem UpperTheory.local_theta_functional :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (r s r' s' : ℕ),
        B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' → ∀ x₀ : Fin n → E, x₀ ≠ 0 → ∀ (v : Pl F) (t : E →ₐ[F] Fv F v)
        (L : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] ℂ),
        (∀ z : Fin d → AE F E, At (evFin F v) (Matrix.vecMulVec (incV F x₀) z) → ∀ φ ∈ SB (Fin n × Fin d → Fv F v),
          ∀ φ₁ ∈ SB (Fin n × Fin d → Fv F v), Acts (evFin F v) (M.co.rho B.ψ (Matrix.vecMulVec (incV F x₀) z)) φ φ₁ → L φ₁ = L φ) →
        ∀ φ ∈ M.SoLoc B.ψ t, L φ = 0 := by sorry
