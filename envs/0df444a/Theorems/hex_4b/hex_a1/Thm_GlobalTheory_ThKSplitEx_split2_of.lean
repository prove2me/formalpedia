-- Prove2me | Theorems.hex_4b.hex_a1.Thm_GlobalTheory_ThKSplitEx_split2_of
-- name    : GlobalTheory.ThKSplitEx.split2_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:12:55.879705+00:00
-- url     : https://prove2.me/theorems/4ba19e20-23f9-5321-bd33-30679dffdf0e
-- title:
--   Th KSplit Ex: split2 of
-- statement:
--   The Th KSplit Ex construction uses the split2 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedPlaneRestriction.lean#L70-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedPlaneRestriction.lean#L70-L114

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdaptedStatement
import Definitions.hex_f6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAbsGtOneStatement
import Definitions.hex_bc.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
import Definitions.hex_ae.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermFundamentalDomainStatement
import Definitions.hex_81.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermHaarVanishStatement
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneRestriction
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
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
noncomputable section
open GlobalTheory GlobalTheory.ThKSplitEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁}

theorem GlobalTheory.ThKSplitEx.split2_of {a a' : ℕ} {W : Spc F E (a + a')} {d₁ : ℕ} {W₁ : Spc F E d₁} {H' : Plane E (a + a') d₁}
    {X : Chars F E} {f : UA σ W.J → ℂ}
    (hlevi : ∀ t : (AE F E)ˣ, ∃ m : UA σ W.J, IsLevi (W₁ := W₁) H' t 1 m)
    (hbig : ∃ t : (AE F E)ˣ, 1 < (absE F E t : ℝ)) (hlt : a' < a)
    (huniq : ∀ (μ₀ : Measure (unip σ W H')) (𝓕₀ : Set (unip σ W H')), μ₀.IsHaarMeasure →
      IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H')) 𝓕₀ μ₀ → μ₀ 𝓕₀ = 1 →
      IsCT H' f (fun h => ∫ u in 𝓕₀, f (u.1 * h) ∂μ₀))
    (hexp : ∀ (μ : Measure (unip σ W H')) (𝓕 : Set (unip σ W H')), μ.IsHaarMeasure →
      IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ h, ∃ A B : ℂ,
        ∀ t m, IsLevi (W₁ := W₁) H' t 1 m →
          ∫ u in 𝓕, f (u.1 * (m * h)) ∂μ = A * lawChr X.α ((a' : ℝ) / 2) t + B * lawChr X.β ((a : ℝ) / 2) t) :
    ∃ fa fb, Split2 W₁ H' X f fa fb := by sorry
