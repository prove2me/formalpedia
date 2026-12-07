-- Prove2me | Theorems.hex_51.hex_06.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeightedNormColumns_zCol_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.WeightedNormColumns.zCol_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:04:42.243922+00:00
-- url     : https://prove2.me/theorems/5106a65d-e122-56df-aaf4-61b7f5f017c7
-- title:
--   Weighted Norm Columns: z Col zero
-- statement:
--   The Weighted Norm Columns construction uses the z Col zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/WeightedNormColumns.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/WeightedNormColumns.lean#L74-L75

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
omit [Fintype n] [DecidableEq n]

theorem GlobalTheory.IndefiniteRowSideFullHecke.WeightedNormColumns.zCol_zero (ρ : ℕ) : zCol n' ρ (fun _ : n => (0 : k)) = 0 := by sorry
