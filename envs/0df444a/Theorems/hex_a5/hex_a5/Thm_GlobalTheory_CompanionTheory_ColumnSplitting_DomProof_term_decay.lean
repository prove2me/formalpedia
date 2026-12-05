-- Prove2me | Theorems.hex_a5.hex_a5.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_term_decay
-- name    : GlobalTheory.CompanionTheory.ColumnSplitting.DomProof.term_decay
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:53:36.260795+00:00
-- url     : https://prove2.me/theorems/a5a57340-61c4-5441-a7b6-1d3f8fa2b689
-- title:
--   Dom Proof: term decay
-- statement:
--   The Dom Proof construction uses the term decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainProperty.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainProperty.lean#L68-L77

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_9e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainProperty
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
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GlobalTheory.CompanionTheory.ColumnSplitting.DomProof.term_decay (b : E → ℂ) (hb : ContDiff ℝ ∞ b) (A : ℕ → ℝ) (hA : ∀ n x, ‖iteratedFDeriv ℝ n b x‖ ≤ A n)
    (hs : ∀ n x, 2 < ‖x‖ → iteratedFDeriv ℝ n b x = 0) (z : ℂ) (k n p : ℕ) (u : E) :
    ‖u‖ ^ p * ‖iteratedFDeriv ℝ n (fun v => z * b (sc E k v)) u‖ ≤ ((2 : ℝ) ^ (k + 1)) ^ p * (‖z‖ * A n) := by sorry
