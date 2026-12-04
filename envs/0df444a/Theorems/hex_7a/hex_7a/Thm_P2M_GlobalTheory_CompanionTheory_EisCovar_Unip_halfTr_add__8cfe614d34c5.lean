-- Prove2me | Theorems.hex_7a.hex_7a.Thm_P2M_GlobalTheory_CompanionTheory_EisCovar_Unip_halfTr_add__8cfe614d34c5
-- name    : P2M_GlobalTheory_CompanionTheory_EisCovar_Unip_halfTr_add__8cfe614d34c5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:49:15.939457+00:00
-- url     : https://prove2.me/theorems/7a7a4d7a-d7b7-5c2b-872a-fc343222bed8
-- title:
--   P2 M Global Theory Companion Theory Eis Covar Unip half Tr add  8cfe614d34c5: P2 M Global Theory Companion Theory Eis Covar Unip half Tr add  8cfe614d34c5
-- statement:
--   The P2 M Global Theory Companion Theory Eis Covar Unip half Tr add  8cfe614d34c5 construction uses the P2 M Global Theory Companion Theory Eis Covar Unip half Tr add  8cfe614d34c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceInnerMul.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceInnerMul.lean#L17-L18

import Mathlib
import Definitions.hex_98.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixMul
import Definitions.hex_57.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceInnerMul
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCovar GlobalTheory.CompanionTheory.EisCovar.Unip
variable {D : D7} {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_EisCovar_Unip_halfTr_add__8cfe614d34c5 (a c : AE D) : halfTr (a + c) = halfTr a + halfTr c := by sorry

alias «GlobalTheory».«CompanionTheory».«EisCovar».«Unip».«halfTr_add'» := P2M_GlobalTheory_CompanionTheory_EisCovar_Unip_halfTr_add__8cfe614d34c5
