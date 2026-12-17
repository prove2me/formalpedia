-- Prove2me | Theorems.hex_db.hex_39.Thm_Formalism_L2_Ker_Cd_KS_locNorm_ambOf_of
-- name    : Formalism.L2.Ker.Cd.KS.locNorm_ambOf_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:37:50.608086+00:00
-- url     : https://prove2.me/theorems/db393e96-02a0-5a18-a5a9-72846ad9bbca
-- title:
--   KS: loc Norm amb Of of
-- statement:
--   The KS construction uses the loc Norm amb Of of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RkVolChain.lean#L400-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RkVolChain.lean#L400-L416

import Definitions.hex_9b.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkVolKerStd
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_2b.hex_b7.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseLinkOfNonzeroDelta
import Definitions.hex_51.hex_53.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseExP
import Definitions.hex_7d.hex_4a.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ProvisionExtensionLink
import Definitions.hex_78.hex_94.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Imports
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_4b.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_GMConjTranspose
import Definitions.hex_0c.hex_20.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemSmulLat
import Definitions.hex_84.hex_64.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdeal
import Definitions.hex_27.hex_ad.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_Reduction
import Definitions.hex_b2.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_EqPOf
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SplitPairOfGen
import Definitions.hex_3a.hex_40.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JArith
import Definitions.hex_8e.hex_5e.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JFinal
import Definitions.hex_a2.hex_e6.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SecondConstantOfTrianglesData
import Definitions.hex_7b.hex_13.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ZeroInjectionMemFourthPower
import Definitions.hex_c3.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_OneEntryMem
import Definitions.hex_c1.hex_db.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_PullMulRight
import Definitions.hex_ee.hex_dd.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SecondConstantHolds
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNoEig
import Definitions.hex_f9.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNormOne
import Definitions.hex_7a.hex_11.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemStandardThetaLatticeIffAdelicIdeal
import Definitions.hex_84.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_FinrankRow
import Definitions.hex_16.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MuConc
import Definitions.hex_f0.hex_f4.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MuFinal
import Definitions.hex_77.hex_c6.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdealAlt
import Definitions.hex_e0.hex_11.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_CharacterFactorUnitaryAction
import Definitions.hex_85.hex_52.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ReductionOf
import Definitions.hex_67.hex_5e.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqFacts
import Definitions.hex_53.hex_c2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqFinal
import Definitions.hex_28.hex_8f.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLComm
import Definitions.hex_6d.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLInput
import Definitions.hex_e2.hex_a0.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLLaw
import Definitions.hex_b5.hex_ef.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLMain
import Definitions.hex_e2.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLMat
import Definitions.hex_95.hex_1d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLTop
import Definitions.hex_2a.hex_e0.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_PolFamInhabited
import Definitions.hex_15.hex_a7.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_RightMoveTrianglesOfUnit
import Definitions.hex_8f.hex_77.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Family
import Definitions.hex_87.hex_fe.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_HfArith
import Definitions.hex_51.hex_fc.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThIndepOfGen
import Definitions.hex_92.hex_e4.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_HermitianPairingIntegral
import Definitions.hex_aa.hex_d2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_HfTrace
import Definitions.hex_96.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_AmbOfENeSd
import Definitions.hex_81.hex_c2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IopIso
import Definitions.hex_9f.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IopNorm
import Definitions.hex_f6.hex_15.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsometryLinkageTrivialLevel
import Definitions.hex_9c.hex_e8.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsometryLinkageAtSplitPrime
import Definitions.hex_a4.hex_81.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkChi
import Definitions.hex_0f.hex_be.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThIndep
import Definitions.hex_2e.hex_16.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThU
import Definitions.hex_31.hex_b9.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_SelfDual
import Definitions.hex_7a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Smooth
import Definitions.hex_12.hex_46.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdLat
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdOKP
import Definitions.hex_94.hex_45.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ThIndep
import Definitions.hex_00.hex_36.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkVolChain
import Theorems.hex_bc.hex_41.Thm_Formalism_L2_Ker_KS_La_left
import Theorems.hex_51.hex_e0.Thm_Formalism_L2_Ker_KS_La_nsmul
import Theorems.hex_12.hex_da.Thm_Formalism_L2_Ker_KS_La_right
import Theorems.hex_a0.hex_da.Thm_Formalism_L2_Ker_KS_YYl_nsmul
import Theorems.hex_16.hex_19.Thm_Formalism_L2_Ker_KS_al_flat
import Theorems.hex_2f.hex_ab.Thm_Formalism_L2_Ker_KS_alpha_flat
import Theorems.hex_2b.hex_1a.Thm_Formalism_L2_Ker_KS_fixed_pb
import Theorems.hex_8a.hex_10.Thm_Formalism_L2_Ker_KS_fnPow_eq
import Theorems.hex_0b.hex_eb.Thm_Formalism_L2_Ker_KS_form_flat
import Theorems.hex_fa.hex_d3.Thm_Formalism_L2_Ker_KS_hPow_hOne
import Theorems.hex_78.hex_6f.Thm_Formalism_L2_Ker_KS_herm_pb
import Theorems.hex_85.hex_fa.Thm_Formalism_L2_Ker_KS_homL_nsmul
import Theorems.hex_3d.hex_a3.Thm_Formalism_L2_Ker_KS_inter_pb
import Theorems.hex_af.hex_1f.Thm_Formalism_L2_Ker_KS_latPow_eq
import Theorems.hex_24.hex_47.Thm_Formalism_L2_Ker_KS_locNorm_ambOf_of
import Theorems.hex_af.hex_08.Thm_Formalism_L2_Ker_KS_locNorm_thF_of
import Theorems.hex_85.hex_a7.Thm_Formalism_L2_Ker_KS_not_dvd_relIdx
import Theorems.hex_72.hex_1f.Thm_Formalism_L2_Ker_KS_opU_pb
import Theorems.hex_f0.hex_51.Thm_Formalism_L2_Ker_KS_relIdx_pb
import Theorems.hex_ec.hex_90.Thm_Formalism_L2_Ker_KS_reps_pb
import Theorems.hex_92.hex_c3.Thm_Formalism_L2_Ker_KS_selfDual_pb
import Theorems.hex_34.hex_05.Thm_Formalism_L2_Ker_KS_semi_pb
import Theorems.hex_26.hex_77.Thm_Formalism_L2_Ker_KS_thF_ambOf
import Theorems.hex_60.hex_0b.Thm_Formalism_L2_Ker_KS_th_pb
import Theorems.hex_61.hex_7b.Thm_Formalism_L2_Th1_H_InterReps_of
import Theorems.hex_07.hex_a9.Thm_Formalism_L2_Th1_H_cosetRepsExist
import Theorems.hex_35.hex_32.Thm_Formalism_L2_Th1_H_semicharacterHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.KS
open Formalism.L2.Ker.KS hiding La_left La_nsmul La_right YYl_nsmul al_flat alpha_flat fixed_pb fnPow_eq form_flat hPow_hOne herm_pb homL_nsmul inter_pb lamM' latPow_eq locNorm_ambOf_of locNorm_thF_of not_dvd_relIdx opU_pb pb relIdx_pb reps_pb selfDual_pb semi_pb thF_ambOf thM' th_pb
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (Sesq IsHerm IsPosDef altE opU dualLat IsSelfDual IsSemiChar fixedBy sumU IsReps relIdx inter Th IsLat matH alphaQ
  CmOK cosetRepsExist InterReps_of semicharacterHom)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh (hSc hPow latPow fnPow LocNormScale LocNormPow LocNormInter)
variable {D : Car} {X : Fields} (s : Seam D X) {a b : ℕ}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)

theorem Formalism.L2.Ker.Cd.KS.locNorm_ambOf_of (hT : LamTie) (hS : LocNormScale) (hP : LocNormPow) (hI : LocNormInter) (χ : Formalism.L2.Ker.Cd.TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)
    (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0) (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])
    (hok : s.Ok) (hcc : Formalism.L2.Ker.Cd.TaylorLogMetric.IsCurveIdeal D cc) (hδ : Formalism.L2.Ker.Cd.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hcm : CmOK a₀ b₀ c₀ D.host.d)
    (hSDM : IsSelfDual (matH (hOne B.L X.Tau)) (lamM' s B))
    (hStM : ∀ x ∈ lamM' s B, Formalism.L2.Th1.F.cmTheta b₀ D.host.d • x ∈ lamM' s B)
    (hThM : thM' s B ∈ Th (matH (hOne B.L X.Tau)) (alphaQ (Real.sqrt D.host.d / 2) (matH (hOne B.L X.Tau))) (lamM' s B))
    (hMM : LocNorm a₀ b₀ D.host.d ha hd lam hlam (hOne B.L X.Tau) (lamM' s B) (thM' s B) p ι)
    (hPD : IsPosDef (matH (hSc X.Tau a b (TaylorLogMetric.area (Formalism.L2.Ker.Cd.TaylorLogMetric.lamOf D cc δ))⁻¹)))
    (hLat : ∀ L L', Formalism.L2.Ker.Cd.TaylorLogMetric.admitted D a b L L' → IsLat (s.laF B.tor L L'))
    (hSt : ∀ L L', Formalism.L2.Ker.Cd.TaylorLogMetric.admitted D a b L L' → ∀ x ∈ s.laF B.tor L L', Formalism.L2.Th1.F.cmTheta b₀ D.host.d • x ∈ s.laF B.tor L L')
    {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
    (hA : Formalism.L2.Ker.Cd.TaylorLogMetric.admitted D a b (s.lat N) (s.lat N')) (hN : s.StdAtP p N) (hN' : s.StdAtP p N')
    (hχ : ‖ι ((ambOf s B χ cD : Amb X).chiF a b N N')‖ ≤ 1) :
    LocNorm a₀ b₀ (ambOf s B χ cD : Amb X).d ha hd lam hlam (hSc X.Tau a b (ambOf s B χ cD : Amb X).sc)
      (Formalism.L2.AlgTh.lamF (ambOf s B χ cD) N N') (Formalism.L2.AlgTh.thF (ambOf s B χ cD) N N') p ι := by sorry
