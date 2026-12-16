-- Prove2me | Theorems.hex_a7.hex_e3.Thm_GlobalTheory_ThKEvKernel_exists_adapted
-- name    : GlobalTheory.ThKEvKernel.exists_adapted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:10:53.827716+00:00
-- url     : https://prove2.me/theorems/a7e36133-f7f9-569b-a9ca-7d811005218e
-- title:
--   Th KEv Kernel: exists adapted
-- statement:
--   The Th KEv Kernel construction uses the exists adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairHypPlaneSplit.lean#L111-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairHypPlaneSplit.lean#L111-L194

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpace
import Definitions.hex_7b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPairSelfDualLatticeIsotropic
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Definitions.hex_e6.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneConstant
import Definitions.hex_e3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionStatement
import Definitions.hex_20.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairLocalFactorStatement
import Definitions.hex_34.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEtaStatement
import Definitions.hex_09.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesawStatement
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_4a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairHypPlaneSplit
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ThKEvKernel
open GlobalTheory.KTowerPlane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKEvKernel.exists_adapted {B : Base F E} (hB : B.IsGood σ) (hE : ∀ v, v ∉ B.P) {n n₁ : ℕ} (hn : n = n₁ + 2)
    {Y : Spc F E n} {r s : ℕ} (hY : Y.IsHerm σ B r s) (x y : Fin n → E) (hxx : form σ Y.J x x = 0)
    (hyy : form σ Y.J y y = 0) (hxy : form σ Y.J x y = 1) (ι : Matrix (Fin n) (Fin n₁) E)
    (horth : ∀ u, form σ Y.J (ι *ᵥ u) x = 0 ∧ form σ Y.J (ι *ᵥ u) y = 0) (hι : Function.Injective ι.mulVec)
    (Y₁ : Spc F E n₁) (hJ₁ : Y₁.J = ιᵀ * Y.J * ι.map σ) :
    ∃ L θ L₁ θ₁ 𝔟, (⟨Y.J, L, θ, Y.bas⟩ : Spc F E n).IsHerm σ B r s ∧
      (⟨Y₁.J, L₁, θ₁, Y₁.bas⟩ : Spc F E n₁).IsHerm σ B (r - 1) (s - 1) ∧
      (⟨x, y, ι, 𝔟⟩ : Plane E n n₁).IsAdapted σ B ⟨Y.J, L, θ, Y.bas⟩ ⟨Y₁.J, L₁, θ₁, Y₁.bas⟩ 0 1 := by sorry
