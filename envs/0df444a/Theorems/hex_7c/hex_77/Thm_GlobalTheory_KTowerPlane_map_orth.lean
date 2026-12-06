-- Prove2me | Theorems.hex_7c.hex_77.Thm_GlobalTheory_KTowerPlane_map_orth
-- name    : GlobalTheory.KTowerPlane.map_orth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:55:25.835033+00:00
-- url     : https://prove2.me/theorems/7c7712a0-e129-5749-b045-39e1b01396ff
-- title:
--   KTower Plane: map orth
-- statement:
--   The KTower Plane construction uses the map orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHyperbolicPlaneSplitHermitianLatticeSpace.lean#L76-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHyperbolicPlaneSplitHermitianLatticeSpace.lean#L76-L87

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorHermitianRankGeThreeIndefinStatement
import Definitions.hex_f5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPairSelfDualLatticeIsotropicStatement
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalComplementEmbeddingHyperbolicPaiStatement
import Definitions.hex_42.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeComapMulVecLinOfLeftInverseMatrixStatement
import Definitions.hex_bf.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionalIdealLatticeLineCoefficientsStatement
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionExtendSwappingHyperbolicPaStatement
import Definitions.hex_0a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionOfHasHermitianSignatureStatement
import Definitions.hex_60.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureComplementHyperbolicPlaneStatement
import Definitions.hex_11.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceBasisHyperbolicPlaneComplementStatement
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.KTowerPlane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.KTowerPlane.map_orth (h : IsCMExt F E σ) (e : E →+* ℂ) {n n₁ : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (ι : Matrix (Fin n) (Fin n₁) E) (x : Fin n → E) (hx : ∀ u, form σ J (ι *ᵥ u) x = 0) :
    (ι.map e)ᵀ *ᵥ (J.map e *ᵥ star (fun i => e (x i))) = 0 := by sorry
