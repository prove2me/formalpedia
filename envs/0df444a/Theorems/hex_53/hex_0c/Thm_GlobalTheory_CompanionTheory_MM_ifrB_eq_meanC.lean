-- Prove2me | Theorems.hex_53.hex_0c.Thm_GlobalTheory_CompanionTheory_MM_ifrB_eq_meanC
-- name    : GlobalTheory.CompanionTheory.MM.ifrB_eq_meanC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:30:25.980046+00:00
-- url     : https://prove2.me/theorems/530ce20d-7c71-51ea-b731-c8019c9c786a
-- title:
--   MM: ifr B eq mean C
-- statement:
--   The MM construction uses the ifr B eq mean C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousPull.lean#L143-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousPull.lean#L143-L165

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_5b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulRight
import Definitions.hex_b4.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralEqThetaPartNondegenerate
import Definitions.hex_5a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightKInvariance
import Definitions.hex_dc.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSchwartzAOfIsMonoFock
import Definitions.hex_32.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPull
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.ThetaGlue
variable {D : D7} {n : ℕ}

theorem GlobalTheory.CompanionTheory.MM.ifrB_eq_meanC (D : D7) (r : ℕ) (V : HSp D) (ν : Measure (GA D V)) (hν : ν.IsHaarMeasure)
    (φ : Mx D V.rank r → ℂ) (μH : Measure (GA D V)) (𝓕 : Set (GA D V)) (hμ : μH.IsHaarMeasure)
    (h𝓕 : IsFundamentalDomain (GQ V) 𝓕 μH) (β : HermE D r) (hβ : β.1.det ≠ 0) :
    IfrB V ν φ β = HeckeCharacterZeroLocus.SiegelWeilU.meanC μH 𝓕
      (HeckeCharacterZeroLocus.SiegelWeilU.thetaS D.host.F D.host.E D.sp.cm.sig V.rank (HSpace.gram V) (fun X => φ (tupOf X))
        {X | HeckeCharacterZeroLocus.SiegelWeilU.gramE D.sp.cm.sig (HSpace.gram V) X = β.1}) := by sorry
