-- Prove2me | Theorems.hex_d5.hex_f1.Thm_PositivityTheory_ThKG_StdDict_lat_from
-- name    : PositivityTheory.ThKG.StdDict.lat_from
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:52.499933+00:00
-- url     : https://prove2.me/theorems/d5f1e782-9af9-5c5f-9d2b-6e3c21f44dd2
-- title:
--   Std Dict: lat from
-- statement:
--   The Std Dict construction uses the lat from property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/VacuumImageIntertwiner.lean#L227-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/VacuumImageIntertwiner.lean#L227-L276

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_df.hex_4b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_LmOfLinBar
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_62.hex_3e.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictMod
import Definitions.hex_7b.hex_36.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictSec
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_52.hex_fd.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_VacuumImageIntertwiner
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_01.hex_8c.Thm_GlobalTheory_CompanionTheory_FinHeis_Implements_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.StdDict
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK PositivityTheory.ThK.SplitDict
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W}
  {ψ : AddChar (AF F) ℂ}
variable {b : GL (Fin n) (Fv F v)} {c : GL (Fin d) (Fv F v)}

theorem PositivityTheory.ThKG.StdDict.lat_from (hσ : IsCMExt F E σ) (h : IsSec σ t sec) (hb : IsSplitBasis t X.L b) (hc : IsSplitBasis t W.L c)
    {Y : Matrix (Fin n) (Fin d) (Fv F v)} (hY : IsInt Y) :
    ∃ γ ∈ latAtV X W v, γ.map (piW t) = b.1 * Y * c.1ᵀ ∧ γ.map (piW (t.comp σ)) = 0 := by sorry
