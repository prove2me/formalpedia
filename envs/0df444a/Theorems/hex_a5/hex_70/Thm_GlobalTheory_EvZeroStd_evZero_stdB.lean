-- Prove2me | Theorems.hex_a5.hex_70.Thm_GlobalTheory_EvZeroStd_evZero_stdB
-- name    : GlobalTheory.EvZeroStd.evZero_stdB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:35:58.878078+00:00
-- url     : https://prove2.me/theorems/a5700db0-14a0-59f3-9e6a-c37e7f55ecac
-- title:
--   Ev Zero Std: ev Zero std B
-- statement:
--   The Ev Zero Std construction uses the ev Zero std B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigASecond.lean#L63-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigASecond.lean#L63-L202

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorIsotropicTranslationCharSplitStatement
import Definitions.hex_33.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardResidueFieldOfRingEquivAdicCompletion
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_36.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingEvaluationCompatibleStatement
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleThetaLiftStatement
import Definitions.hex_48.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFlipMatchSurjectiveStatement
import Definitions.hex_38.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocalSchwartzIntertwineStatement
import Definitions.hex_12.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigASecond
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EvZeroStd

theorem GlobalTheory.EvZeroStd.evZero_stdB : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ e' ei' ev', IsEv B G.M' G₁.M' 1 H'.ι (iso0 a' H') e' → IsLocPart G.M' G₁.M' e' ei' ev' → ∀ v : B.P, v.1 ∈ X.T →
    ∀ ι' ι₁', G.M'.IsLinBar B.ψ (B.τ v) (G.V'.bas v) (G.W.bas v) ι' → G₁.M'.IsLinBar B.ψ (B.τ v) (G₁.V'.bas v) (G₁.W.bas v) ι₁' →
      ι' (G.M'.vac v) = Set.indicator {Y | ∀ i j, Y i j ∈ v.1.adicCompletionIntegers F} 1 → ι₁' (G₁.M'.vac v) = Set.indicator {Y | ∀ i j, Y i j ∈ v.1.adicCompletionIntegers F} 1 →
      ∀ φ' ∈ SB (Fin a' × Fin (b + 2 + a') → Fv F v.1), ι' φ' = stdB (chrW X.ν (B.τ v)) (unifAt v.1) (condExp (chrW X.ν (B.τ v))) (b + 2) a' →
      ∀ φ₁' ∈ SB (Fin a' × Fin (b + a') → Fv F v.1), ι₁' φ₁' = stdB (chrW X.ν (B.τ v)) (unifAt v.1) (condExp (chrW X.ν (B.τ v))) b a' →
        ev' v φ' = ((Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(((condExp (chrW X.ν (B.τ v))) * a' : ℕ) : ℤ))) • φ₁' := by sorry
