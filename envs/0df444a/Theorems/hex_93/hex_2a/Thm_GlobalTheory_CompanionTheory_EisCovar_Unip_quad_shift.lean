-- Prove2me | Theorems.hex_93.hex_2a.Thm_GlobalTheory_CompanionTheory_EisCovar_Unip_quad_shift
-- name    : GlobalTheory.CompanionTheory.EisCovar.Unip.quad_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:49:37.003898+00:00
-- url     : https://prove2.me/theorems/932af893-d1f9-5858-b495-73fd01315a65
-- title:
--   Unip: quad shift
-- statement:
--   The Unip construction uses the quad shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceInnerMul.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceInnerMul.lean#L57-L66

import Mathlib
import Definitions.hex_98.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixMul
import Definitions.hex_57.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceInnerMul
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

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

theorem GlobalTheory.CompanionTheory.EisCovar.Unip.quad_shift (V : HSp D) {b : Mx D n n} (hb : adj b = b) (z x : Mx D V.rank n) :
    halfTr (Matrix.trace (b * GlobalTheory.StdUnn.inner V (z + x) (z + x))) =
      halfTr (Matrix.trace (b * GlobalTheory.StdUnn.inner V z z)) + trA (Matrix.trace (GlobalTheory.StdUnn.inner V z (x ⬝ b))) +
        halfTr (Matrix.trace (GlobalTheory.StdUnn.inner V x (x ⬝ b))) := by sorry
