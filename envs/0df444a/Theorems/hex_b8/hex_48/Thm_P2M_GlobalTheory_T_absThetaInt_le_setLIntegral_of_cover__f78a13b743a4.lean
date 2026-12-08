-- Prove2me | Theorems.hex_b8.hex_48.Thm_P2M_GlobalTheory_T_absThetaInt_le_setLIntegral_of_cover__f78a13b743a4
-- name    : P2M_GlobalTheory_T_absThetaInt_le_setLIntegral_of_cover__f78a13b743a4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:35:05.004485+00:00
-- url     : https://prove2.me/theorems/b8489a30-cdc9-5aef-8eeb-bf839445a248
-- title:
--   P2 M Global Theory T abs Theta Int le set LIntegral of cover  f78a13b743a4: P2 M Global Theory T abs Theta Int le set LIntegral of cover  f78a13b743a4
-- statement:
--   The P2 M Global Theory T abs Theta Int le set LIntegral of cover  f78a13b743a4 construction uses the P2 M Global Theory T abs Theta Int le set LIntegral of cover  f78a13b743a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsThetaIntLeSetLIntegralOfCoverStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsThetaIntLeSetLIntegralOfCoverStatement.lean#L12-L13

import Mathlib
import Definitions.hex_41.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsThetaIntLeSetLIntegralOfCover
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_21.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsThetaIntLeSetLIntegralOfCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_absThetaInt_le_setLIntegral_of_cover__f78a13b743a4 : ∀ (D : D7) (V : HSp D) (n : ℕ) (ν : Measure (GA D V)), ν.IsHaarMeasure → ∀ φ : Mx D V.rank n → ℂ, Continuous φ → ∀ S : Set (GA D V), MeasurableSet S → (∀ g, ∃ γ ∈ GQ V, ∃ s ∈ S, g = γ * s) → GlobalTheory.SiegelFormula.absThetaInt V ν φ ≤ ∫⁻ g in S, GlobalTheory.SiegelFormula.absTheta V φ g ∂ν := by sorry

alias «GlobalTheory».«T».«absThetaInt_le_setLIntegral_of_cover'» := P2M_GlobalTheory_T_absThetaInt_le_setLIntegral_of_cover__f78a13b743a4
