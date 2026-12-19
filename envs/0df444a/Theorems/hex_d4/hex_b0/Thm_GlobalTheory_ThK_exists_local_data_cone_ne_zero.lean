-- Prove2me | Theorems.hex_d4.hex_b0.Thm_GlobalTheory_ThK_exists_local_data_cone_ne_zero
-- name    : GlobalTheory.ThK.exists_local_data_cone_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T13:13:41.398417+00:00
-- url     : https://prove2.me/theorems/d4b0778f-bff7-53a7-870d-c2d139776e5b
-- title:
--   Th K: exists local data cone ne zero
-- statement:
--   The Th K construction uses the exists local data cone ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTransferAlongConfigAThird.lean#L14-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTransferAlongConfigAThird.lean#L14-L108

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedTensorSchwartzFunctionStatement
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictedTensorRepresentativeStatement
import Definitions.hex_0b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigAStatement
import Definitions.hex_a9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigASecondStatement
import Definitions.hex_fa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigAThird
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open Classical

theorem GlobalTheory.ThK.exists_local_data_cone_ne_zero : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a'))
    (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    CfgA B G G₁ H H' → IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ (ei : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a')))
      (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (b + 2 + a') → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (b + a') → Fv F v) → ℂ),
      ei ≠ 0 → (∀ v, ev v (G.M.vac v) = G₁.M.vac v ∧ (SB _).map (ev v) = SB _) →
      (∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M.vac v) → e (pure f φ) = pure (ei f) fun v => ev v (φ v)) →
    ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K →
    ∀ (μKi : Measure (KAt K (evI F))) (μi : Measure (idelesAt E (evI F))) (μKf : ∀ v : Pl F, Measure (KAt K (evFin F v)))
      (μf : ∀ v : Pl F, Measure (idelesAt E (evFin F v))), IsNormK K (evI F) μKi → μi.IsHaarMeasure →
      (∀ v, IsNormK K (evFin F v) (μKf v)) → (∀ v, IsNormE E v (μf v)) → ∀ T : Finset (Pl F), X.T ⊆ T →
    ∀ (f₁ : SInf F (Fin b × Fin (b + a'))) (φ₁ : ∀ v : Pl F, (Fin b × Fin (b + a') → Fv F v) → ℂ) (h₁ : UA σ G₁.W.J),
      (∀ v, φ₁ v ∈ SB _) → (∀ v ∉ T, φ₁ v = G₁.M.vac v) → G₁.M.I om₁ (pure f₁ φ₁) h₁ ≠ 0 →
      ∃ f ∈ G.M.Pol B.ψ B.emb, ∃ φ : ∀ v : Pl F, (Fin (b + 2) × Fin (b + 2 + a') → Fv F v) → ℂ,
        (∀ v, φ v ∈ SB _) ∧ (∀ v ∉ T, φ v = G.M.vac v) ∧
        G₁.M.I om₁ (pure (coneInf B G.M om ei K μKi μi (shiftA H H') X.ν ((b + 2 - a') / 2) f) (fun v => if v ∈ T then coneFin B G.M om v (ev v) K (μKf v) (μf v) (shiftA H H') X.ν ((b + 2 - a') / 2) (φ v) else G₁.M.vac v)) h₁ ≠ 0 := by sorry
