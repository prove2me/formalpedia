-- Prove2me | Theorems.hex_ba.hex_01.Thm_PositivityTheory_RdEc_translate_mem
-- name    : PositivityTheory.RdEc.translate_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:30:54.510164+00:00
-- url     : https://prove2.me/theorems/ba012ee7-299a-5e18-8290-25c9ccc8f0c3
-- title:
--   Rd Ec: translate mem
-- statement:
--   The Rd Ec construction uses the translate mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/WeilSiegelFormula/WeilSiegelSchwartz/EcHeisSch.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/WeilSiegelFormula/WeilSiegelSchwartz/EcHeisSch.lean#L20-L40

import Mathlib
import Definitions.hex_57.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceInnerMul
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumDoubledOfSchrodingerFormulas
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_c2.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_EcHeisSch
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
open PositivityTheory PositivityTheory.RdEc
variable {D : D7}

theorem PositivityTheory.RdEc.translate_mem (θ : InfFam D) {m n : ℕ} (x : Mx D m n) {φ : Mx D m n → ℂ} (hφ : φ ∈ schwartzA θ m n) :
    (fun z => φ (z + x)) ∈ schwartzA θ m n := by sorry
