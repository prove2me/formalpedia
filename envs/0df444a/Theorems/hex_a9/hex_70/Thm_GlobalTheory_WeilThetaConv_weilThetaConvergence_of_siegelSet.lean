-- Prove2me | Theorems.hex_a9.hex_70.Thm_GlobalTheory_WeilThetaConv_weilThetaConvergence_of_siegelSet
-- name    : GlobalTheory.WeilThetaConv.weilThetaConvergence_of_siegelSet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T07:20:24.284616+00:00
-- url     : https://prove2.me/theorems/a97058f6-6d3e-5cce-85b0-fe9417ef400f
-- title:
--   Weil Theta Conv: weil Theta Convergence of siegel Set
-- statement:
--   The Weil Theta Conv construction uses the weil Theta Convergence of siegel Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilThetaConvergenceOfSiegelSet.lean#L23-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilThetaConvergenceOfSiegelSet.lean#L23-L54

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_1e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatAdelicMatrixContinuousLeMajorant
import Definitions.hex_66.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatAdelicMatrixOfMemAdelicSchwartz
import Definitions.hex_11.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsThetaSumSiegelSetLeTorusPowerStatement
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianWittFrameColumnsLeWittIndexStatement
import Definitions.hex_f4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSiegelTorusConeModulusLtTopStatement
import Definitions.hex_21.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsThetaIntLeSetLIntegralOfCoverStatement
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilThetaConvergenceOfSiegelSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal TensorProduct Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilThetaConv

theorem GlobalTheory.WeilThetaConv.weilThetaConvergence_of_siegelSet (hRT : GlobalTheory.Published.SiegelSetUnitary) : GlobalTheory.Published.WeilThetaConvergence := by sorry
