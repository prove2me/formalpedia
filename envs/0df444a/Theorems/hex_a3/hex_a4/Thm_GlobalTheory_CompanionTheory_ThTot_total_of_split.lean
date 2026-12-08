-- Prove2me | Theorems.hex_a3.hex_a4.Thm_GlobalTheory_CompanionTheory_ThTot_total_of_split
-- name    : GlobalTheory.CompanionTheory.ThTot.total_of_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:01:54.870218+00:00
-- url     : https://prove2.me/theorems/a3a4ac8e-9f41-5e52-961f-c39549948c84
-- title:
--   Th Tot: total of split
-- statement:
--   The Th Tot construction uses the total of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FockTotalOfEuclidean.lean#L47-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FockTotalOfEuclidean.lean#L47-L117

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_3e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IkedaPartialFourierIntegralMemAdelicSchwartz
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_9a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRight
import Definitions.hex_22.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTotalOfEuclidean
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot

theorem GlobalTheory.CompanionTheory.ThTot.total_of_split {G Z Y : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z] [LocallyCompactSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [T2Space Y] [TotallyDisconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : G ≃ₜ+ Z × Y) (m : Measure G) [m.IsAddHaarMeasure] (lam : Measure Z) [lam.IsAddHaarMeasure]
    (ν : Measure Y) [ν.IsAddHaarMeasure] (T : Set (Z → ℂ)) (hT : ∀ t ∈ T, Continuous t ∧ Integrable t lam)
    (hE : ∀ w : Z → ℂ, Continuous w → (∃ B : ℝ, ∀ z, ‖w z‖ ≤ B) → (∀ t ∈ T, ∫ z, w z * conj (t z) ∂lam = 0) → w = 0)
    (u : G → ℂ) (hu : Continuous u) (hB : ∃ B : ℝ, ∀ x, ‖u x‖ ≤ B)
    (h : ∀ t ∈ T, ∀ k ∈ GlobalTheory.WeilM.SB Y, ∫ x, u x * conj (t (e x).1 * k (e x).2) ∂m = 0) : u = 0 := by sorry
