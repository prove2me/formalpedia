-- Prove2me | Theorems.hex_54.hex_97.Thm_P2M_GlobalTheory_CompanionTheory_EisCellsPInv_mat_mul__6b6838a20d8a
-- name    : P2M_GlobalTheory_CompanionTheory_EisCellsPInv_mat_mul__6b6838a20d8a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:22:18.297746+00:00
-- url     : https://prove2.me/theorems/549728c4-43a3-5a2f-8140-e0321624f6db
-- title:
--   P2 M Global Theory Companion Theory Eis Cells PInv mat mul  6b6838a20d8a: P2 M Global Theory Companion Theory Eis Cells PInv mat mul  6b6838a20d8a
-- statement:
--   The P2 M Global Theory Companion Theory Eis Cells PInv mat mul  6b6838a20d8a construction uses the P2 M Global Theory Companion Theory Eis Cells PInv mat mul  6b6838a20d8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinSiegelParabolicInvariance.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinSiegelParabolicInvariance.lean#L105-L106

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_19.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSiegelParabolicInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCellsPInv
open Matrix PositivityTheory.GramSchwartzFunctions.EC
variable {D : D7}

theorem P2M_GlobalTheory_CompanionTheory_EisCellsPInv_mat_mul__6b6838a20d8a {n : ℕ} (x y : G D n) : mat (x * y) = mat x * mat y := by sorry

alias «GlobalTheory».«CompanionTheory».«EisCellsPInv».«mat_mul'» := P2M_GlobalTheory_CompanionTheory_EisCellsPInv_mat_mul__6b6838a20d8a
