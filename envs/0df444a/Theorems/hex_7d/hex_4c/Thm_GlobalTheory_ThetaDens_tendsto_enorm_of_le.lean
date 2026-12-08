-- Prove2me | Theorems.hex_7d.hex_4c.Thm_GlobalTheory_ThetaDens_tendsto_enorm_of_le
-- name    : GlobalTheory.ThetaDens.tendsto_enorm_of_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T04:25:36.682188+00:00
-- url     : https://prove2.me/theorems/7d4cbd43-625f-5ff6-9878-2adb7b044a6a
-- title:
--   Theta Dens: tendsto enorm of le
-- statement:
--   The Theta Dens construction uses the tendsto enorm of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AbsThetaIntegralLeSobolevSeminorm.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AbsThetaIntegralLeSobolevSeminorm.lean#L20-L27

import Mathlib
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_aa.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCommonLevelSobolevBoundWeilCompactStatement
import Definitions.hex_32.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSobolevBoundThetaPointwiseStatement
import Definitions.hex_ac.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LscSeminormThetaFunctionsLevelLeSobolevStatement
import Definitions.hex_ef.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AbsThetaIntegralLeSobolevSeminorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec delta ThetaClause)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
open GlobalTheory.Size (sobO thetaLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ThetaDens
open GlobalTheory GlobalTheory.ThetaDens

theorem GlobalTheory.ThetaDens.tendsto_enorm_of_le {v : ℕ → ℂ} {a : ℂ} {s : ℕ → ℝ≥0∞} (C : ℝ≥0) (hs : Filter.Tendsto s Filter.atTop (nhds 0))
    (h : ∀ j, ‖v j - a‖ₑ ≤ C * s j) : Filter.Tendsto (fun j => ‖v j‖ₑ) Filter.atTop (nhds ‖a‖ₑ) := by sorry
