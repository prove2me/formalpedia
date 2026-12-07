-- Prove2me | Theorems.hex_5e.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeightedNormColumns_flatE_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.WeightedNormColumns.flatE_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:03:39.094665+00:00
-- url     : https://prove2.me/theorems/5ef40357-18e3-54d6-8462-518c9e99bbdf
-- title:
--   Weighted Norm Columns: flat E zero
-- statement:
--   The Weighted Norm Columns construction uses the flat E zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/WeightedNormColumns.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/WeightedNormColumns.lean#L77-L83

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_WeightedNormColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.FinPl GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedNormColumns
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {p : SplitPt D k} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.IndefiniteRowSideFullHecke.WeightedNormColumns.flatE_zero (χ : AddChar k Circle) (ν : Measure k) (ρ : ℕ)
    (Φ : Matrix (n ⊕ Fin (2 * ρ)) (n' ⊕ Fin (2 * ρ + 1)) k → ℂ) (x₀ : Matrix n n' k) :
    flatE χ ν ρ Φ (fromCols x₀ 0) = GlobalTheory.RootEx.opE χ ν (ρ + 1) Φ x₀ := by sorry
