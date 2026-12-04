-- Prove2me | Theorems.hex_6d.hex_60.Thm_GlobalTheory_CompanionTheory_EisUnfold_Summand_sub_group
-- name    : GlobalTheory.CompanionTheory.EisUnfold.Summand.sub_group
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:01:07.564173+00:00
-- url     : https://prove2.me/theorems/6d60f3f2-f896-59a0-bf65-5359b2a7d362
-- title:
--   Summand: sub group
-- statement:
--   The Summand construction uses the sub group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockWeilActionThetaUnfolding.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockWeilActionThetaUnfolding.lean#L73-L74

import Mathlib
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Definitions.hex_6c.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockWeilActionThetaUnfolding
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisUnfold GlobalTheory.CompanionTheory.EisUnfold.Summand
variable {D : D7}

theorem GlobalTheory.CompanionTheory.EisUnfold.Summand.sub_group {G : Type*} [AddCommGroup G] (a b c d : G) : a - b - (c - d) = a - b - c + d := by sorry
