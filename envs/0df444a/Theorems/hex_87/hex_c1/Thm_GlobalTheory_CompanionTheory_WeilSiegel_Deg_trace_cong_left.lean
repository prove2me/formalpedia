-- Prove2me | Theorems.hex_87.hex_c1.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Deg_trace_cong_left
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Deg.trace_cong_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T22:24:50.0985+00:00
-- url     : https://prove2.me/theorems/87c16a86-a879-583a-9688-0bc0366d7f40
-- title:
--   Deg: trace cong left
-- statement:
--   The Deg construction uses the trace cong left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCoefficientCongruencePullback.lean#L163-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCoefficientCongruencePullback.lean#L163-L168

import Mathlib
import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_31.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_DetLift
import Definitions.hex_b3.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCoefficientCongruencePullback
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Deg
variable {D : D7}

theorem GlobalTheory.CompanionTheory.WeilSiegel.Deg.trace_cong_left {r : ℕ} (P A b Q : Mx D r r) :
    Matrix.trace (P ⬝ (A ⬝ b ⬝ Q)) = Matrix.trace (Q ⬝ P ⬝ A ⬝ b) := by sorry
