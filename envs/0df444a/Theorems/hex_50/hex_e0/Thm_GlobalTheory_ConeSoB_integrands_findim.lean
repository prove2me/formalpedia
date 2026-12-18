-- Prove2me | Theorems.hex_50.hex_e0.Thm_GlobalTheory_ConeSoB_integrands_findim
-- name    : GlobalTheory.ConeSoB.integrands_findim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:26:00.684437+00:00
-- url     : https://prove2.me/theorems/50e09614-d9e0-5fe6-a2b8-bb667a46100d
-- title:
--   Cone So B: integrands findim
-- statement:
--   The Cone So B construction uses the integrands findim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBEvaluationThetaEquivariant.lean#L33-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBEvaluationThetaEquivariant.lean#L33-L130

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ab.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantMaxCompactActionStatement
import Definitions.hex_34.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBSchwartzBruhatLatticeStatement
import Definitions.hex_7c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenTripleRelationStatement
import Definitions.hex_b4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompactStatement
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationThetaEquivariant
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
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConeSoB

theorem GlobalTheory.ConeSoB.integrands_findim : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E) {a b : ℕ}
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (e' : Fn F (b + 2) (a + (b + 2)) →ₗ[ℂ] Fn F b (a + b)), IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (ei : SInf F (Fin (b + 2) × Fin (a + (b + 2))) →L[ℂ] SInf F (Fin b × Fin (a + b)))
      (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (a + (b + 2)) → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (a + b) → Fv F v) → ℂ),
    ei ≠ 0 → (∀ v, ev v (G.M'.vac v) = G₁.M'.vac v ∧ (SB _).map (ev v) = SB _) →
    (∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M'.vac v) → e' (pure f φ) = pure (ei f) fun v => ev v (φ v)) →
    ∀ (K : Subgroup (UA σ G.V'.J)), IsStab B K →
    ∀ (μK₁ : Measure (KAt K (evFin F B.v₁))) (μ₁ : Measure (idelesAt E (evFin F B.v₁))),
    IsNormK K (evFin F B.v₁) μK₁ → IsNormE E B.v₁ μ₁ →
    ∀ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F B.v₁),
    ∃ V : Submodule ℂ ((Fin b × Fin (a + b) → Fv F B.v₁) → ℂ), FiniteDimensional ℂ V ∧ V ≤ SB _ ∧
      (∀ (k : KAt K (evFin F B.v₁)) (l : idelesAt E (evFin F B.v₁)),
        (fun y => coneFinInt B G.M' om' B.v₁ (ev B.v₁) (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) φ k.1 l.1 y) ∈ V) ∧
      ∀ y, (∀ k : KAt K (evFin F B.v₁), Integrable (fun l : idelesAt E (evFin F B.v₁) =>
          coneFinInt B G.M' om' B.v₁ (ev B.v₁) (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) φ k.1 l.1 y) μ₁) ∧
        Integrable (fun k : KAt K (evFin F B.v₁) => ∫ l : idelesAt E (evFin F B.v₁),
          coneFinInt B G.M' om' B.v₁ (ev B.v₁) (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) φ k.1 l.1 y ∂μ₁) μK₁ := by sorry
