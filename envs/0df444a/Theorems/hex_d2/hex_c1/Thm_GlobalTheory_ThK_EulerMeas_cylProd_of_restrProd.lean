-- Prove2me | Theorems.hex_d2.hex_c1.Thm_GlobalTheory_ThK_EulerMeas_cylProd_of_restrProd
-- name    : GlobalTheory.ThK.EulerMeas.cylProd_of_restrProd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:39:17.440557+00:00
-- url     : https://prove2.me/theorems/d2c16101-cb8e-5ac4-a9be-49843e2ddd8d
-- title:
--   Euler Meas: cyl Prod of restr Prod
-- statement:
--   The Euler Meas construction uses the cyl Prod of restr Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarStabilizerNormalizedLocalProduct.lean#L28-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarStabilizerNormalizedLocalProduct.lean#L28-L54

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompFinMemIntLocAdele
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitIdelesOpenStatement
import Definitions.hex_cb.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesCompactOfLocalBoundsStatement
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_62.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitAtUnitArch
import Definitions.hex_3c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComponents
import Definitions.hex_d4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtUnitArchOfMemIdelesAt
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIOneSubEInf
import Definitions.hex_a9.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerNormalizedLocalProduct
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
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EulerMeas
open MeasureTheory.Measure

theorem GlobalTheory.ThK.EulerMeas.cylProd_of_restrProd {G ι κ : Type} {H : ι → Type} {P : κ → Type} {Ya : ι → Type} {Yf : κ → Type}
    [Fintype ι] [Group G] [∀ i, Group (H i)] [∀ k, Group (P k)] [TopologicalSpace G] [∀ i, TopologicalSpace (H i)]
    [∀ k, TopologicalSpace (P k)] [MeasurableSpace G] [∀ i, MeasurableSpace (H i)] [∀ k, MeasurableSpace (P k)]
    [∀ i, MeasurableSpace (Ya i)] [∀ k, MeasurableSpace (Yf k)]
    {p : ∀ i, G →* H i} {q : ∀ k, G →* P k} {K : ∀ k, Subgroup (P k)} {μi : ∀ i, Measure (H i)}
    {μf : ∀ k, Measure (P k)} {μ : Measure G}
    (h : GlobalTheory.AdelicU.IsRestrProd p q K μi μf μ) (ja : ∀ i, H i → Ya i) (jf : ∀ k, P k → Yf k)
    (hja : ∀ i, Measurable (ja i)) (hjf : ∀ k, Measurable (jf k)) (Kb : ∀ k, Set (Yf k))
    (hKbm : ∀ k, MeasurableSet (Kb k)) (hKb : ∀ k, jf k ⁻¹' Kb k = K k) :
    GlobalTheory.RestrMeas.IsCylProd (fun i g => ja i (p i g)) (fun k g => jf k (q k g)) Kb
      (fun i => (μi i).map (ja i)) (fun k => (μf k).map (jf k)) μ := by sorry
