-- Prove2me | Theorems.hex_9b.hex_5f.Thm_P2M_GlobalTheory_CompanionTheory_EisCovar_mat_mul_inv__2635ca10e7cf
-- name    : P2M_GlobalTheory_CompanionTheory_EisCovar_mat_mul_inv__2635ca10e7cf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:32:07.83972+00:00
-- url     : https://prove2.me/theorems/9b5f3c7f-da26-5c57-a3a0-7c9aef527ed8
-- title:
--   P2 M Global Theory Companion Theory Eis Covar mat mul inv  2635ca10e7cf: P2 M Global Theory Companion Theory Eis Covar mat mul inv  2635ca10e7cf
-- statement:
--   The P2 M Global Theory Companion Theory Eis Covar mat mul inv  2635ca10e7cf construction uses the P2 M Global Theory Companion Theory Eis Covar mat mul inv  2635ca10e7cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockMatrixMul.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockMatrixMul.lean#L37-L38

import Mathlib
import Definitions.hex_cf.hex_52.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_HeisSch
import Definitions.hex_98.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixMul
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCovar
variable {D : D7} {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_EisCovar_mat_mul_inv__2635ca10e7cf (g : G D n) : mat g * mat g⁻¹ = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«EisCovar».«mat_mul_inv'» := P2M_GlobalTheory_CompanionTheory_EisCovar_mat_mul_inv__2635ca10e7cf
