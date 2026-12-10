-- Prove2me | Theorems.hex_92.hex_7b.Thm_GlobalTheory_SplitTransportPair_right_action
-- name    : GlobalTheory.SplitTransportPair.right_action
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:40:48.582293+00:00
-- url     : https://prove2.me/theorems/927b8c7d-e585-517b-8c3a-463ca8c0b6b8
-- title:
--   Split Transport Pair: right action
-- statement:
--   The Split Transport Pair construction uses the right action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSBZero.lean#L338-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSBZero.lean#L338-L378

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_95.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEmbeddingAtEveryPlace
import Definitions.hex_cf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnipotentAdditive
import Definitions.hex_03.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeHermitianSkewStatement
import Definitions.hex_b6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalGoodPlaceEquivariant
import Definitions.hex_75.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalUnramifiedVector
import Definitions.hex_32.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalLocalUniqueness
import Definitions.hex_6f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRightMulTranspose
import Definitions.hex_78.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsExists
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSBZero
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.Published
open scoped TensorProduct Matrix GlobalTheory.VacAny GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SplitTransportPair
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
variable {X : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.SplitTransportPair.right_action (hcm : IsCMExt F E σ) (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (hstd : IsStd ψ)
    (hXh : ∀ i j, σ (X.J j i) = X.J i j) (hXd : X.J.det ≠ 0) (hWh : ∀ i j, σ (W.J j i) = -W.J i j) (hWd : W.J.det ≠ 0)
    (χX χW : Chr F E) (om : Rep σ X W) (hWeil : M.IsWeil ψ χX χW om) (v : Pl F) (t : E →ₐ[F] Fv F v)
    (ι : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin d) (Fv F v) → ℂ)) (hι : M.IsLinW ψ t 1 1 ι)
    (h : UA σ W.J) (g : GL (Fin d) (Fv F v)) (hg : (mat h).map (piW t) = (GlobalTheory.SplitFlip.invT g).1)
    (hex : ∀ φ ∈ SB (Fin n × Fin d → Fv F v), ∃ φ₁ ∈ SB (Fin n × Fin d → Fv F v), Acts (evFin F v) (om (1, h)) φ φ₁) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ φ ∈ SB (Fin n × Fin d → Fv F v), ∀ φ₁, Acts (evFin F v) (om (1, h)) φ φ₁ →
      ι φ₁ = s • GlobalTheory.SplitWeil.om 1 g (1 : GL (Fin n) (Fv F v)) (ι φ) := by sorry
