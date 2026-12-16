-- Prove2me | Theorems.hex_69.hex_86.Thm_PositivityTheory_PfWsf_Hand_TupleUntupling_mem_schwartzA_of_sb
-- name    : PositivityTheory.PfWsf.Hand.TupleUntupling.mem_schwartzA_of_sb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T15:48:16.261477+00:00
-- url     : https://prove2.me/theorems/6986c670-c579-5d67-aad0-26eafe61d793
-- title:
--   Tuple Untupling: mem schwartz A of sb
-- statement:
--   The Tuple Untupling construction uses the mem schwartz A of sb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/WeilSiegelFormula/WeilSiegelSchwartz/HermitianIntegrability/ExistsSchwartzOfIsSchwartzArch.lean#L51-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/WeilSiegelFormula/WeilSiegelSchwartz/HermitianIntegrability/ExistsSchwartzOfIsSchwartzArch.lean#L51-L70

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_db.hex_85.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_HermitianIntegrability_UntupTupOf
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_6b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralContinuousStatement
import Definitions.hex_69.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLocallySummableBoundStatement
import Definitions.hex_c2.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoissonSummationHermitianLatticeStatement
import Definitions.hex_2d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionSchwartzBruhat
import Definitions.hex_7f.hex_e2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_HermitianIntegrability_ExistsSchwartzOfIsSchwartzArch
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open PositivityTheory PositivityTheory.PfWsf PositivityTheory.PfWsf.Hand PositivityTheory.PfWsf.Hand.TupleUntupling
variable {D : D7}

theorem PositivityTheory.PfWsf.Hand.TupleUntupling.mem_schwartzA_of_sb (θ : InfFam D) (hθ : IsInfFam θ) {m r : ℕ} (Φ : (Fin r → Fin m → AE D) → ℂ)
    (hΦ : GlobalTheory.Published.SiegelOneVector.IsSchwartzBruhat (F := D.host.F) (E := D.host.E) Φ) :
    (fun y : Mx D m r => Φ (untup y)) ∈ schwartzA θ m r := by sorry
