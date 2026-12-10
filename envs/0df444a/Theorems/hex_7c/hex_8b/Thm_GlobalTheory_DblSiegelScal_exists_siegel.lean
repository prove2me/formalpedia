-- Prove2me | Theorems.hex_7c.hex_8b.Thm_GlobalTheory_DblSiegelScal_exists_siegel
-- name    : GlobalTheory.DblSiegelScal.exists_siegel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:10:03.339721+00:00
-- url     : https://prove2.me/theorems/7c8b00fb-a9bc-5c26-8eb6-32b229c06be1
-- title:
--   Dbl Siegel Scal: exists siegel
-- statement:
--   The Dbl Siegel Scal construction uses the exists siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleScalingLocalVanishing.lean#L239-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleScalingLocalVanishing.lean#L239-L304

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_a3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksSubOne
import Definitions.hex_33.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIntertwine
import Definitions.hex_bc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DistribHaarCharEqAddEquivAddHaarChar
import Definitions.hex_55.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzAdelicEqSpanPure
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilObjectsInhabited
import Definitions.hex_f6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentMapsForThetaTriple
import Definitions.hex_2a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumTwistedVacuumConditionDoubledLattic
import Definitions.hex_66.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleScalingLocalVanishing
import Theorems.hex_c5.hex_57.Thm_GlobalTheory_Div_CoordOpp_incM_map_piW
import Theorems.hex_26.hex_ce.Thm_GlobalTheory_Div_CoordOpp_piW_cA
import Theorems.hex_7c.hex_a8.Thm_GlobalTheory_FourSumComposition_piW_cA
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ec.hex_0c.Thm_GlobalTheory_OppLinChar_piW_cA
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_b8.hex_47.Thm_GlobalTheory_SrcHalfOne_piW_cA
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.KSplit
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped Matrix Kronecker
noncomputable section
open GlobalTheory GlobalTheory.DblSiegelScal
open Matrix MeasureTheory
open GlobalTheory.SplitGLLift GlobalTheory.SplitIdele GlobalTheory.DblScal
open GlobalTheory.Div.CoordOpp (piW_cA incM_map_piW)
open scoped GlobalTheory.VacAny
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}

theorem GlobalTheory.DblSiegelScal.exists_siegel (h : IsCMExt F E σ) (t : E →ₐ[F] Fv F v) {d : ℕ} {J : Matrix (Fin d) (Fin d) E}
    (hJ : IsUnit (J.map t).det) (c : GL (Fin d) (Fv F v)) {p : UD σ J} (hp : p ∈ UDAt σ J (evFin F v))
    {T : Matrix (Fin d) (Fin d) (Fv F v)}
    (hT : (locMatD t c p).val * (diagCols (Fin d) : Matrix (Fin d ⊕ Fin d) (Fin d) (Fv F v)) =
      (diagCols (Fin d) : Matrix (Fin d ⊕ Fin d) (Fin d) (Fv F v)) * T) :
    ∃ (T₀ : GL (Fin d) (Fv F v)) (y : (Fv F v)ˣ) (N : GL (Fin d) (AE F E)), T₀.val = T ∧
      (p : GL (Fin d ⊕ Fin d) (AE F E)).val * (diagCols (Fin d) : Matrix (Fin d ⊕ Fin d) (Fin d) (AE F E)) =
        (diagCols (Fin d) : Matrix (Fin d ⊕ Fin d) (Fin d) (AE F E)) * N.val ∧
      GeneralLinearGroup.det N = idl h t (GlobalTheory.SplitFlip.gdet T₀, y⁻¹) ∧
      GlobalTheory.SplitFlip.gdet (locMatD t c p) = GlobalTheory.SplitFlip.gdet T₀ * y := by sorry
