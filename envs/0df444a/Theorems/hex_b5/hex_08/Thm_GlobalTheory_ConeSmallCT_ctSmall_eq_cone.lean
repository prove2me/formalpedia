-- Prove2me | Theorems.hex_b5.hex_08.Thm_GlobalTheory_ConeSmallCT_ctSmall_eq_cone
-- name    : GlobalTheory.ConeSmallCT.ctSmall_eq_cone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T16:52:26.52847+00:00
-- url     : https://prove2.me/theorems/b5086694-6c24-5345-93a3-5129402481e0
-- title:
--   Cone Small CT: ct Small eq cone
-- statement:
--   The Cone Small CT construction uses the ct Small eq cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBEigenIntegralMeasure.lean#L36-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBEigenIntegralMeasure.lean#L36-L185

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_a7.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinThetaPairingStabilizerStatement
import Definitions.hex_ed.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHaarStabilizerUnfoldingStatement
import Definitions.hex_03.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHaarStabilizerIntegralStatement
import Definitions.hex_9e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralFactorStatement
import Definitions.hex_7f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralVanishingStatement
import Definitions.hex_0a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicContinuationDistinctConstantsStatement
import Definitions.hex_37.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentativesStatement
import Definitions.hex_6d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitExistenceStatement
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_66.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorIdeleNormalizedAbsIdeleHalfAtInfinity
import Definitions.hex_4e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenIntegralMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ConeSmallCT

theorem GlobalTheory.ConeSmallCT.ctSmall_eq_cone : GlobalTheory.ThK.KP → GlobalTheory.ConeSmall.EisAtMinusRho → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b)
    (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ (K : Subgroup (UA σ G.V'.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ), IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure →
      ∃ C : ℂ, C ≠ 0 ∧ ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
      ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∃ fa : UA σ G.W.J → ℂ, HasLaw G₁.W H' X.α (((b + 2 : ℕ) : ℝ) / 2) fa ∧
        IsCT H' (G.M'.I om' Φ') (fa + fun h => C * GlobalTheory.ConeSmall.coneI B G G₁ H H' e' K μK μ X.ν om' om₁' Φ' (((a - (b + 2)) / 2 + 1 : ℕ) : ℂ) h) := by sorry
