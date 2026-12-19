-- Prove2me | Theorems.hex_69.hex_3a.Thm_GlobalTheory_NwAvgComp_symp_Q
-- name    : GlobalTheory.NwAvgComp.symp_Q
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:32:21.88754+00:00
-- url     : https://prove2.me/theorems/693a8455-d04b-568c-a8c5-a90476c53dcb
-- title:
--   Nw Avg Comp: symp Q
-- statement:
--   The Nw Avg Comp construction uses the symp Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneSecondForm.lean#L98-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneSecondForm.lean#L98-L119

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairConverse
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_27.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizerStatement
import Definitions.hex_85.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSkewComplement
import Definitions.hex_8c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicPlaneVanishesAdelicStatement
import Definitions.hex_12.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicEmbeddedVanishesAdelicStatement
import Definitions.hex_62.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRestrictedPlaneStatement
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDimensionBoundStatement
import Definitions.hex_21.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalModelCoordinatesStatement
import Definitions.hex_f6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLagrangianSubspaceExistsStatement
import Definitions.hex_c3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpaceStatement
import Definitions.hex_1d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticInjectivePlaneCoordinates
import Definitions.hex_a6.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneDecompositionOfPair
import Definitions.hex_b5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneThetaIntegralStatement
import Definitions.hex_8e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneSecondForm
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
noncomputable section
open GlobalTheory GlobalTheory.NwAvgComp
open GlobalTheory.MixedLagr (IsMixed lagr hat)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d d₁ d₂ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} {V₁ : Spc F E d₂}
open GlobalTheory.MixedLagrX

theorem GlobalTheory.NwAvgComp.symp_Q {B : Base F E} {H' : Plane E d d₁} {i₀ i₁ : ℕ} (hH : H'.IsAdapted σ B W W₁ i₀ i₁) {H : Plane E n d₂}
    (hxx : form σ X.J H.x H.x = 0) (horth : ∀ u, form σ X.J (H.ι *ᵥ u) H.x = 0 ∧ form σ X.J (H.ι *ᵥ u) H.y = 0)
    (hgram : V₁.J = H.ιᵀ * X.J * H.ι.map σ) (M : Model σ X W) (M₁ : Model σ V₁ W) (M₂ : Model σ V₁ W₁)
    {m m' : Matrix (Fin n) (Fin d) (AE F E)} (h : Q M₂ H H' m) (h' : Q M₂ H H' m') :
    (M.co.e m).1 ⬝ᵥ (M.co.e m').2 - (M.co.e m').1 ⬝ᵥ (M.co.e m).2 = 0 := by sorry
