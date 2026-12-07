-- Prove2me | Theorems.hex_ba.hex_a3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_leftGrp_eq_d61b8eefe899
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_leftGrp_eq_d61b8eefe899
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:14.703482+00:00
-- url     : https://prove2.me/theorems/baa369a7-bc88-5b96-b71c-5ba71c3c1b4d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Const Mod left Grp eq d61b8eefe899: P2 M Global Theory Companion Theory Hypotheses  Const Mod left Grp eq d61b8eefe899
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Const Mod left Grp eq d61b8eefe899 construction uses the P2 M Global Theory Companion Theory Hypotheses  Const Mod left Grp eq d61b8eefe899 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermModerateGrowthInherited.lean#L171-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermModerateGrowthInherited.lean#L171-L183

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_09.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConstantTermParabolic
import Definitions.hex_0f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviDecompositionGradedIsotropicFlagStatement
import Definitions.hex_63.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedRealLineDerivUnitaryAdelicStatement
import Definitions.hex_32.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealOneParamProductChartAdelicUnitaryStatement
import Definitions.hex_28.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivRealOneParamProductLevelStatement
import Definitions.hex_89.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffConstantTermCocompactSmoothParameterFamiStatement
import Definitions.hex_89.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermModerateGrowthInherited
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConstMod
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open GlobalTheory.AutomorphicL2Unitary (LeftInv)
open GlobalTheory.Cusp (Cocompact constTermOn)
open GlobalTheory.UAut.ConstAut
open GlobalTheory.ThK.SmoothLev (IsSmModOn)
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_leftGrp_eq_d61b8eefe899 (h : IsCMExt F E σ) (hJ : IsHermND σ J) {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
    (hW : IsWittFrame σ J X Y) (S : Finset (Fin r)) :
    leftGrp σ J (X.submatrix id (Fin.castLE (top_le S)))
        (fun i : Fin (top S) => (S.filter (· < Fin.castLE (top_le S) i)).card) =
      GlobalTheory.StdPar.unip σ J X S ⊔ (ratPts σ J ⊓ GlobalTheory.StdPar.levi σ J X Y S) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConstMod».«leftGrp_eq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_leftGrp_eq_d61b8eefe899
