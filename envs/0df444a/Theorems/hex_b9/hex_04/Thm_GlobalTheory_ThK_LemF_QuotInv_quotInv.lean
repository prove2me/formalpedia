-- Prove2me | Theorems.hex_b9.hex_04.Thm_GlobalTheory_ThK_LemF_QuotInv_quotInv
-- name    : GlobalTheory.ThK.LemF.QuotInv.quotInv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T04:28:13.690993+00:00
-- url     : https://prove2.me/theorems/b904b18b-8fd8-50c7-9827-872363d36a54
-- title:
--   Quot Inv: quot Inv
-- statement:
--   The Quot Inv construction uses the quot Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerHaarTriple.lean#L22-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerHaarTriple.lean#L22-L111

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_05.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusGroupMeasureDecompositionStatement
import Definitions.hex_26.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalClosedStatement
import Definitions.hex_62.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyCompactStatement
import Definitions.hex_09.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurableStatement
import Definitions.hex_bb.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarRightInvariantStatement
import Definitions.hex_43.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalContinuousStatement
import Definitions.hex_d5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalStabilizerMemStatement
import Definitions.hex_8b.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCompactSubgroupTopologyStatement
import Definitions.hex_37.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarTriple
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_cf.hex_73.Thm_GlobalTheory_Orb_HasOrbInt_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)

theorem GlobalTheory.ThK.LemF.QuotInv.quotInv : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K → ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (v : Pl F) (μK : Measure (KAt K (evFin F v))) (μ : Measure (idelesAt E (evFin F v))), μK.IsHaarMeasure →
      μ.IsHaarMeasure → ∀ m : (AE F E)ˣ → UA σ G.V.J,
      (∀ t ∈ idelesAt E (evFin F v), IsLevi H t (1 : UA σ G₁.V.J) (m t) ∧ m t ∈ UAt σ G.V (evFin F v)) →
      ∀ f : UA σ G.V.J → ℂ,
      (∀ q ∈ UAt σ G.V (evFin F v), mat q *ᵥ incV F H.x = incV F H.x → ∀ x ∈ UAt σ G.V (evFin F v), f (q * x) = f x) →
      Continuous (fun x : UAtSub σ G.V (evFin F v) => f x.1) →
      (∀ g ∈ UAt σ G.V (evFin F v), Integrable (fun p : KAt K (evFin F v) × idelesAt E (evFin F v) =>
          f ((m p.2.1)⁻¹ * p.1.1 * g) * ((absE F E p.2.1 : ℝ) : ℂ) ^ (b + 1)) (μK.prod μ)) →
      ∀ g ∈ UAt σ G.V (evFin F v),
        ∫ k, ∫ t, f ((m t.1)⁻¹ * k.1 * g) * ((absE F E t.1 : ℝ) : ℂ) ^ (b + 1) ∂μ ∂μK =
          ∫ k, ∫ t, f ((m t.1)⁻¹ * k.1) * ((absE F E t.1 : ℝ) : ℂ) ^ (b + 1) ∂μ ∂μK := by sorry
