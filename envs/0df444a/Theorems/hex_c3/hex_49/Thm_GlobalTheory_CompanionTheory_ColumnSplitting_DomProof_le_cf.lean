-- Prove2me | Theorems.hex_c3.hex_49.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_le_cf
-- name    : GlobalTheory.CompanionTheory.ColumnSplitting.DomProof.le_cf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:55:11.743736+00:00
-- url     : https://prove2.me/theorems/c3495262-d97e-57b9-a921-0a8e8d3b7b82
-- title:
--   Dom Proof: le cf
-- statement:
--   The Dom Proof construction uses the le cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainProperty.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainProperty.lean#L87-L98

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

theorem GlobalTheory.CompanionTheory.ColumnSplitting.DomProof.le_cf {C : ℕ → ℝ} (hC : ∀ N, 0 ≤ C N) {r y : ℝ} (hr : 0 ≤ r) (h : ∀ N : ℕ, (1 + r) ^ N * y ≤ C N) {k : ℕ}
    (hk : (2 : ℝ) ^ k ≤ 2 * (1 + r)) : y ≤ cf C k := by sorry
