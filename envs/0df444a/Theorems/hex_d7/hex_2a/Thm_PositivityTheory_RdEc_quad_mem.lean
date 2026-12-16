-- Prove2me | Theorems.hex_d7.hex_2a.Thm_PositivityTheory_RdEc_quad_mem
-- name    : PositivityTheory.RdEc.quad_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:24:27.451618+00:00
-- url     : https://prove2.me/theorems/d72a1d69-4020-50ce-b618-9ad6732b8f92
-- title:
--   Rd Ec: quad mem
-- statement:
--   The Rd Ec construction uses the quad mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/WeilSiegelFormula/WeilSiegelSchwartz/EcHeisSch.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/WeilSiegelFormula/WeilSiegelSchwartz/EcHeisSch.lean#L42-L56

import Mathlib
import Definitions.hex_57.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceInnerMul
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumDoubledOfSchrodingerFormulas
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_c2.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_WeilSiegelFormula_WeilSiegelSchwartz_EcHeisSch
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem PositivityTheory.RdEc.quad_mem {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D)
    {n : ℕ} (b : Mx D n n) (hb : adj b = b) {φ : Mx D V.rank n → ℂ} (hφ : φ ∈ schwartzA θ V.rank n) :
    (fun z => ψ (halfTr (Matrix.trace (b * GlobalTheory.StdUnn.inner V z z))) * φ z) ∈ schwartzA θ V.rank n := by sorry
