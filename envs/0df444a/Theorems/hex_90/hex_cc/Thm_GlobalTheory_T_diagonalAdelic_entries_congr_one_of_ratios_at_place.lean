-- Prove2me | Theorems.hex_90.hex_cc.Thm_GlobalTheory_T_diagonalAdelic_entries_congr_one_of_ratios_at_place
-- name    : GlobalTheory.T.diagonalAdelic_entries_congr_one_of_ratios_at_place
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:43:00.906763+00:00
-- url     : https://prove2.me/theorems/90cc38fe-07f3-543c-8fdd-b8b39a846844
-- title:
--   T: diagonal Adelic entries congr one of ratios at place
-- statement:
--   The T construction uses the diagonal Adelic entries congr one of ratios at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DiagonalAdelicEntriesCongrOneOfRatiosAtPlaceStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DiagonalAdelicEntriesCongrOneOfRatiosAtPlaceStatement.lean#L12-L13

import Mathlib
import Definitions.hex_a9.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiagonalAdelicEntriesCongrOneOfRatiosAtPlace
import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_dc.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiagonalAdelicEntriesCongrOneOfRatiosAtPlaceStatement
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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diagonalAdelic_entries_congr_one_of_ratios_at_place : ∀ (D : D7) (ρ : ℕ) (v : Pl D) (t : GL (Fin ρ) (AE D)), (∀ i j, i ≠ j → t.1 i j = 0) → (∀ i, (t⁻¹).1 i i - 1 ∈ intAt D (· = v)) → (∀ i j : Fin ρ, j.1 = i.1 + 1 → t.1 i i * (t⁻¹).1 j j - 1 ∈ intAt D (· = v)) → (∀ i : Fin ρ, i.1 + 1 = ρ → t.1 i i - 1 ∈ intAt D (· = v)) → ∀ i, t.1 i i - 1 ∈ intAt D (· = v) := by sorry
