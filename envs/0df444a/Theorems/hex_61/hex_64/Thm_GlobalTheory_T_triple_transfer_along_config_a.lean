-- Prove2me | Theorems.hex_61.hex_64.Thm_GlobalTheory_T_triple_transfer_along_config_a
-- name    : GlobalTheory.T.triple_transfer_along_config_a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:46:43.008599+00:00
-- url     : https://prove2.me/theorems/6164db96-d2d0-52b4-919c-a896a8780b44
-- title:
--   T: triple transfer along config a
-- statement:
--   The T construction uses the triple transfer along config a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTransferAlongConfigAStatement.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTransferAlongConfigAStatement.lean#L12-L32

import Mathlib
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigA
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_0b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigAStatement
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.triple_transfer_along_config_a : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a'))
    (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    CfgA B G G₁ H H' → IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ (ei : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a')))
      (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (b + 2 + a') → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (b + a') → Fv F v) → ℂ),
      ei ≠ 0 → (∀ v, ev v (G.M.vac v) = G₁.M.vac v ∧ (SB _).map (ev v) = SB _) →
      (∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M.vac v) → e (pure f φ) = pure (ei f) fun v => ev v (φ v)) →
    ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K → ∀ (v : Pl F) (μKv : Measure (KAt K (evFin F v)))
      (μv : Measure (idelesAt E (evFin F v))), IsNormK K (evFin F v) μKv → IsNormE E v μv →
    ∀ l : ((Fin b × Fin (b + a') → Fv F v) → ℂ) → ℂ,
      (∀ p ∈ SB (Fin b × Fin (b + a') → Fv F v), ∀ q ∈ SB (Fin b × Fin (b + a') → Fv F v), l (p + q) = l p + l q) →
      (∀ c : ℂ, ∀ p ∈ SB (Fin b × Fin (b + a') → Fv F v), l (c • p) = c * l p) →
      (∃ p ∈ SB (Fin b × Fin (b + a') → Fv F v), l p ≠ 0) →
      (∀ g ∈ UAt σ G₁.V (evFin F v), ∀ p ∈ SB (Fin b × Fin (b + a') → Fv F v), ∀ p₁ ∈ SB (Fin b × Fin (b + a') → Fv F v),
        Acts (evFin F v) (om₁ (g, 1)) p p₁ → l p₁ = l p) →
      ∃ φ ∈ SB (Fin (b + 2) × Fin (b + 2 + a') → Fv F v),
        coneFin B G.M om v (ev v) K μKv μv (shiftA H H') X.ν ((b + 2 - a') / 2) φ ∈ SB (Fin b × Fin (b + a') → Fv F v) ∧
        l (coneFin B G.M om v (ev v) K μKv μv (shiftA H H') X.ν ((b + 2 - a') / 2) φ) ≠ 0 := by sorry
