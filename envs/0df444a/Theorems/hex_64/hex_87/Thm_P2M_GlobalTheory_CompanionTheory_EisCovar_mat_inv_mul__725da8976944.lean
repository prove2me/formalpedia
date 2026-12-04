-- Prove2me | Theorems.hex_64.hex_87.Thm_P2M_GlobalTheory_CompanionTheory_EisCovar_mat_inv_mul__725da8976944
-- name    : P2M_GlobalTheory_CompanionTheory_EisCovar_mat_inv_mul__725da8976944
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:32:39.094507+00:00
-- url     : https://prove2.me/theorems/648784d9-f74d-5c5d-85d8-6c168f9598e2
-- title:
--   P2 M Global Theory Companion Theory Eis Covar mat inv mul  725da8976944: P2 M Global Theory Companion Theory Eis Covar mat inv mul  725da8976944
-- statement:
--   The P2 M Global Theory Companion Theory Eis Covar mat inv mul  725da8976944 construction uses the P2 M Global Theory Companion Theory Eis Covar mat inv mul  725da8976944 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockMatrixMul.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockMatrixMul.lean#L34-L35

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

theorem P2M_GlobalTheory_CompanionTheory_EisCovar_mat_inv_mul__725da8976944 (g : G D n) : mat g⁻¹ * mat g = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«EisCovar».«mat_inv_mul'» := P2M_GlobalTheory_CompanionTheory_EisCovar_mat_inv_mul__725da8976944
