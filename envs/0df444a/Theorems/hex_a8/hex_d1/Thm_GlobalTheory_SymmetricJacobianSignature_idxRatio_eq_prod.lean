-- Prove2me | Theorems.hex_a8.hex_d1.Thm_GlobalTheory_SymmetricJacobianSignature_idxRatio_eq_prod
-- name    : GlobalTheory.SymmetricJacobianSignature.idxRatio_eq_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:21:19.481262+00:00
-- url     : https://prove2.me/theorems/a8d1dc1d-eee4-5b38-abb9-ba0be82cc14d
-- title:
--   Symmetric Jacobian Signature: idx Ratio eq prod
-- statement:
--   The Symmetric Jacobian Signature construction uses the idx Ratio eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CellVolumeMulCoef.lean#L512-L577
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CellVolumeMulCoef.lean#L512-L577

import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowGrpEq
import Definitions.hex_53.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RepresentationAtEveryPlace
import Definitions.hex_9f.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowPeriodGroupsSplitRealFiniteLargeDepth
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestMemLatticeStabilizerOfLocalMatrices
import Definitions.hex_52.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemFinitePointsOfHasLocalLatticeMatrices
import Definitions.hex_e8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMemProjEqOnFinset
import Definitions.hex_e8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiMeasureUnitriangularCoordinates
import Definitions.hex_6c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseUnipotentVolumeConjDiagonalUnitsGLMul
import Definitions.hex_12.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MeasureEqRelIndexMul
import Definitions.hex_cc.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CellVolumeMulCoef
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped NNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.SymmetricJacobianSignature
open GlobalTheory.RootEx GlobalTheory.RowRep GlobalTheory.LocGrp GlobalTheory.SplitWeil GlobalTheory.SplitFlip

theorem GlobalTheory.SymmetricJacobianSignature.idxRatio_eq_prod {G H ι : Type} [Group G] [Group H] [Fintype ι] {L : ι → Type} [∀ w, Group (L w)] (f : G →* H)
    (φ : ∀ w, H →* L w) (K P : Subgroup H) [P.Normal] (N O : ∀ w, Subgroup (L w))
    (hK : ∀ k ∈ K, ∀ w, φ w k ∈ O w) (hK' : ∀ y ∈ P, (∀ w, φ w y ∈ O w) → y ∈ K)
    (hN : ∀ x w, φ w (f x) ∈ N w) (hN' : ∀ y ∈ P, (∀ w, φ w y ∈ N w) → y ∈ f.range)
    (hP : ∀ g : ∀ w, L w, ∃ y ∈ P, ∀ w, φ w y = g w) (b r : H) (hr : r ∈ P) (s h : ∀ w, L w) (hs : ∀ w, s w ∈ O w)
    (hrs : ∀ w, φ w r = s w * h w) (hn : ∀ w y, y ∈ N w ↔ (φ w b * s w)⁻¹ * y * (φ w b * s w) ∈ N w) :
    idxRatio ((cj K b).comap f) ((cj K (b * r)).comap f) =
      ∏ w, idxRatio (N w ⊓ O w) (N w ⊓ (O w).map (MulAut.conj (h w)).toMonoidHom) := by sorry
