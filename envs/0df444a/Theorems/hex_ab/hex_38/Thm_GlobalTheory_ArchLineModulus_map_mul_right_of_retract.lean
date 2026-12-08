-- Prove2me | Theorems.hex_ab.hex_38.Thm_GlobalTheory_ArchLineModulus_map_mul_right_of_retract
-- name    : GlobalTheory.ArchLineModulus.map_mul_right_of_retract
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:14:40.588354+00:00
-- url     : https://prove2.me/theorems/ab38ddf4-540f-5351-b7e6-cd6939442f56
-- title:
--   Arch Line Modulus: map mul right of retract
-- statement:
--   The Arch Line Modulus construction uses the map mul right of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineStabilizerModulusHaar.lean#L17-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineStabilizerModulusHaar.lean#L17-L70

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLineStab
import Definitions.hex_d3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseB
import Definitions.hex_57.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSignatureDropsByPlane
import Definitions.hex_7f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerModulusHaar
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.IwasawaKAvgInt
noncomputable section
open GlobalTheory GlobalTheory.ArchLineModulus

theorem GlobalTheory.ArchLineModulus.map_mul_right_of_retract {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] (j : A →* G) (r : G →* A) (hj : Continuous j) (hr : Continuous r)
    (hrj : ∀ a, r (j a) = a) (hc : ∀ a k, r k = 1 → Commute (j a) k) (μ : Measure A) [μ.IsHaarMeasure] (a : A) :
    μ.map (· * a) = Measure.modularCharacterFun (j a) • μ := by sorry
