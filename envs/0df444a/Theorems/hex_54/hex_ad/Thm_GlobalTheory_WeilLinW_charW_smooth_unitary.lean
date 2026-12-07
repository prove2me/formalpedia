-- Prove2me | Theorems.hex_54.hex_ad.Thm_GlobalTheory_WeilLinW_charW_smooth_unitary
-- name    : GlobalTheory.WeilLinW.charW_smooth_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:17:15.849482+00:00
-- url     : https://prove2.me/theorems/54adda07-0cbf-51a8-96f8-903da4bb3292
-- title:
--   Weil Lin W: char W smooth unitary
-- statement:
--   The Weil Lin W construction uses the char W smooth unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearWeilFunctionalDeterminedByUnramified.lean#L30-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearWeilFunctionalDeterminedByUnramified.lean#L30-L142

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_06.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupSurjectsGeneralLinearRightStatement
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDeterminantOpenImageStatement
import Definitions.hex_9b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalUnitaryActionPreservesStatement
import Definitions.hex_ca.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLinearWittModelNonvanishingStatement
import Definitions.hex_06.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqRightTranslateStatement
import Definitions.hex_47.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqSchwartzPosFiniteStatement
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationOneUnitsNhdsStatement
import Definitions.hex_97.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAddHaarMatrixSpaceStatement
import Definitions.hex_85.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalDeterminedByUnramified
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
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open MeasureTheory Topology
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WeilLinW

theorem GlobalTheory.WeilLinW.charW_smooth_unitary : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ v, X.Good v →
    ∀ (t : E →ₐ[F] Fv F v) (ι : ((Fin a × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin a) (Fin (a + a')) (Fv F v) → ℂ)), G.M.IsLinW B.ψ t 1 1 ι → ∀ β₀ : (Fv F v)ˣ →* ℂˣ, (∀ h ∈ UAt σ G.W (evFin F v), ∃ h' : GL (Fin (a + a')) (Fv F v), (mat h).map (piW t) = h'.1 ∧
      ∀ φ ∈ SB (Fin a × Fin (a + a') → Fv F v), ∀ φ₁ ∈ SB (Fin a × Fin (a + a') → Fv F v), Acts (evFin F v) (om (1, h)) φ φ₁ → ι φ₁ = GlobalTheory.SplitFlip.omA 1 β₀ 1 h' (ι φ)) →
    GlobalTheory.SmGL.IsSmoothChar β₀ ∧ GlobalTheory.SmGL.IsUnitaryChar β₀ := by sorry
