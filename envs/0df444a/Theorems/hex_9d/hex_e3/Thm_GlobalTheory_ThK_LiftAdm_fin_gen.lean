-- Prove2me | Theorems.hex_9d.hex_e3.Thm_GlobalTheory_ThK_LiftAdm_fin_gen
-- name    : GlobalTheory.ThK.LiftAdm.fin_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:44:03.911522+00:00
-- url     : https://prove2.me/theorems/9de3a7c7-89c7-5d8a-bfd8-fa5ea006aa8c
-- title:
--   Lift Adm: fin gen
-- statement:
--   The Lift Adm construction uses the fin gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousGlReindex.lean#L286-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousGlReindex.lean#L286-L372

import Mathlib
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensional
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSBZero
import Definitions.hex_81.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryLiftTendstoOne
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearFunctionalGoodPlace
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalDarbouxFixesThetaDistributionStatement
import Definitions.hex_e2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticHermitianSkewStatement
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicIntegrableOnDomainStatement
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSpanLocalTensorsStatement
import Definitions.hex_b1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalFormStatement
import Definitions.hex_59.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLatticeStatement
import Definitions.hex_fe.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedIsAdmissibleStatement
import Definitions.hex_f3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGlReindex
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar GlobalTheory.ThK.TowerInt
open GlobalTheory.ThK.LiftConst GlobalTheory.ThK.SplitInv GlobalTheory.ThK.CoinvFin GlobalTheory.SplitUnitLift
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LiftAdm
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.ThK.LiftAdm.fin_gen (hK : KP) {B : Base F E} {Mo : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}
    (hP : IsPair B Mo χX χW om r s r' s') (hXd : X.J.det ≠ 0) (hYd : W.J.det ≠ 0) (v : Pl F) (τ : E →ₐ[F] Fv F v)
    (L₁ : GL (Fin n) (Fv F v) →* UA σ X.J) (hL₁c : Continuous L₁) (hL₁ : ∀ g, L₁ g ∈ UAt σ X (evFin F v))
    (hL₁t : ∀ g, (mat (L₁ g)).map (piW τ) = g.val)
    (hW : ∀ h : GL (Fin d) (Fv F v), ∃ y ∈ UAt σ W (evFin F v), (mat y).map (piW τ) = h.val)
    (ρ : (Fin n × Fin d → AF F) → ℂ) (hρ : ∀ φ ∈ SB (Fin n × Fin d → Fv F v), Rest (evFin F v) φ ρ)
    (K : Subgroup (GL (Fin n) (Fv F v))) (hKo : IsOpen (K : Set (GL (Fin n) (Fv F v)))) :
    ∃ A : Set ((Fin n × Fin d → Fv F v) → ℂ), A.Finite ∧ (∀ a ∈ A, a ∈ SB (Fin n × Fin d → Fv F v)) ∧
      ∀ χ ∈ SB (Fin n × Fin d → Fv F v), (∀ k ∈ K, om (L₁ k, 1) (tens (evFin F v) χ ρ) = tens (evFin F v) χ ρ) →
        tens (evFin F v) χ ρ ∈ Submodule.span ℂ
          {x | ∃ a ∈ A, ∃ y ∈ UAt σ W (evFin F v), x = om (1, y) (tens (evFin F v) a ρ)} := by sorry
