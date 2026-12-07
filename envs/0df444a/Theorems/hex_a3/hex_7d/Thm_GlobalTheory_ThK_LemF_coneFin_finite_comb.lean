-- Prove2me | Theorems.hex_a3.hex_7d.Thm_GlobalTheory_ThK_LemF_coneFin_finite_comb
-- name    : GlobalTheory.ThK.LemF.coneFin_finite_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:47:54.016368+00:00
-- url     : https://prove2.me/theorems/a37d1710-2a53-5dda-a487-34d184b437ec
-- title:
--   Lem F: cone Fin finite comb
-- statement:
--   The Lem F construction uses the cone Fin finite comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPartEvalStabilizer.lean#L15-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPartEvalStabilizer.lean#L15-L136

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_d9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCompactLocalSchwartz
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairLocalPartCaseAStatement
import Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleAbsPowerIntegrable
import Definitions.hex_24.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartEvalStabilizer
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF

theorem GlobalTheory.ThK.LemF.coneFin_finite_comb : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ ei ev, GlobalTheory.ThK.LemF.IsLocPart G.M G₁.M e ei ev →
    ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K → ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (v : Pl F) (μK : Measure (KAt K (evFin F v))) (μ : Measure (idelesAt E (evFin F v))), μK.IsHaarMeasure →
      μ.IsHaarMeasure → ∀ φ ∈ SB (Fin (b + 2) × Fin (b + 2 + a') → Fv F v),
      ∃ (N : ℕ) (g : Fin N → (Fin b × Fin (b + a') → Fv F v) → ℂ) (c : Fin N → ℂ), (∀ i, g i ∈ SB (Fin b × Fin (b + a') → Fv F v)) ∧
        ∀ (L : ((Fin b × Fin (b + a') → Fv F v) → ℂ) →ₗ[ℂ] ((Fin b × Fin (b + a') → Fv F v) → ℂ)) (y : Fin b × Fin (b + a') → Fv F v),
          ∫ k, ∫ l, L (ev v (locOp v (G.M.co.rho B.ψ (partFin v (shiftA H H' l.1))) (locOp v (om (k.1, 1)) φ))) y *
            (X.ν l.1 : ℂ) * ((absE F E l.1 : ℝ) : ℂ) ^ ((b + 2 - a') / 2) ∂μ ∂μK = ∑ i, c i * L (g i) y := by sorry
