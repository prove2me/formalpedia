-- Prove2me | Theorems.hex_7b.hex_52.Thm_UpperTheory_theta_countable_functional_bound
-- name    : UpperTheory.theta_countable_functional_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:55:29.701786+00:00
-- url     : https://prove2.me/theorems/7b52c90d-dcab-5d2b-a6c0-9367a6ef58cb
-- title:
--   Upper Theory: theta countable functional bound
-- statement:
--   The Upper Theory construction uses the theta countable functional bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ThetaCountableFunctionalBound.lean#L74-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ThetaCountableFunctionalBound.lean#L74-L142

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_22.hex_e8.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaCountableFunctionalBound
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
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

theorem UpperTheory.theta_countable_functional_bound :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W)
        (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
        ∀ (ι : Type) [Countable ι] (l : ι → Fn F n d →ₗ[ℂ] ℂ), (∀ i, l i ∈ (adeleClass F).adm (Fin n × Fin d)) →
        (∀ Φ ∈ schA F (Fin n × Fin d), Summable fun i => ‖l i Φ‖) → ∀ Ψ ∈ schA F (Fin n × Fin d),
        ∀ K : Set (UA σ X.J × UA σ W.J), IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ∑' i, ‖l i (om p Ψ)‖ ≤ C := by sorry
