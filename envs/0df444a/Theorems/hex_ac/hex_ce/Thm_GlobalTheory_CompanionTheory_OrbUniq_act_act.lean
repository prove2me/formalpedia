-- Prove2me | Theorems.hex_ac.hex_ce.Thm_GlobalTheory_CompanionTheory_OrbUniq_act_act
-- name    : GlobalTheory.CompanionTheory.OrbUniq.act_act
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:27:16.671606+00:00
-- url     : https://prove2.me/theorems/accee7ff-85a0-5bc7-91ff-de1fdd551cb9
-- title:
--   Orb Uniq: act act
-- statement:
--   The Orb Uniq construction uses the act act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEqSmulOfInvariant.lean#L163-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEqSmulOfInvariant.lean#L163-L172

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_3f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEqSmulOfInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbUniq
variable {D : D7} {r t : ℕ}

theorem GlobalTheory.CompanionTheory.OrbUniq.act_act (V : HSp D) (e : AE D) (g h : GA D V) (a b : Mx D r t) (z : Mx D V.rank r × Mx D V.rank t) :
    act V e g a (act V e h b z) = act V e (g * h) (a + b) z := by sorry
