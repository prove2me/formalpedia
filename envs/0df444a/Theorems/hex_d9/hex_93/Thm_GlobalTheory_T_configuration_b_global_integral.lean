-- Prove2me | Theorems.hex_d9.hex_93.Thm_GlobalTheory_T_configuration_b_global_integral
-- name    : GlobalTheory.T.configuration_b_global_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:54:40.409989+00:00
-- url     : https://prove2.me/theorems/d993a79b-43c1-5b37-aa2e-d0dfabbdca60
-- title:
--   T: configuration b global integral
-- statement:
--   The T construction uses the configuration b global integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationBGlobalIntegral.lean#L74-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationBGlobalIntegral.lean#L74-L139

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_7a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensInclInjective
import Definitions.hex_08.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JmConjTranspose
import Definitions.hex_f6.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineSecondStatement
import Definitions.hex_da.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPolynomialsInclusionLe
import Definitions.hex_7a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBGlobalIntegral
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl
open GlobalTheory.LeviBeta GlobalTheory.FockBottom

theorem GlobalTheory.T.configuration_b_global_integral : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a (b + 2)) (Rf : FinMaps F a (b + 2))
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F a b) (Rf₁ : FinMaps F a b),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∀ (P Q R₀ S₀ : ℕ) (A : InfinitePlace F → Matrix (Fin a) (Ix P Q) ℂ)
        (C₁ : InfinitePlace F → Matrix (Fin (a + b)) (Ix R₀ S₀) ℂ)
        (C : InfinitePlace F → Matrix (Fin (a + (b + 2))) (Ix (R₀ + 1) (S₀ + 1)) ℂ)
        (Φ₁ : Tens F P Q R₀ S₀ →ₗ[ℂ] SInf F (Fin a × Fin (a + b)))
        (Φ : Tens F P Q (R₀ + 1) (S₀ + 1) →ₗ[ℂ] SInf F (Fin a × Fin (a + (b + 2)))) (r₀ : Fin (R₀ + 1)) (s₀ : Fin (S₀ + 1)),
        GlobalTheory.FockBridge.IsFockData B G₁.M A C₁ Φ₁ → GlobalTheory.FockBridge.IsFockData B G.M A C Φ →
        GlobalTheory.FockBridge.IsAdaptedFrame B H' C r₀ s₀ → IsCompat B H' C C₁ r₀ s₀ →
        ∀ k ∈ KInf σ G.W B.emb, ∀ t : (AE F E)ˣ, IsLevi H' t (1 : UA σ G₁.W.J) k → ∀ T : Tens F P Q R₀ S₀,
          Acts (evI F) (om (1, k)) (Φ (tensIncl F P Q r₀ s₀ T))
            ⇑(((X.β t : ℂ) * (((absE F E t : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ)) • Φ (tensIncl F P Q r₀ s₀ T)) := by sorry
